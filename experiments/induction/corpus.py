"""Generate independent Lean obligations from the TIP benchmarks."""
import argparse
import re
from pathlib import Path


def parse(text):
    stack = [[]]
    for t in re.findall(r'\(|\)|\|[^|]*\||[^()\s]+', re.sub(r';.*', '', text)):
        if t == '(':
            stack.append([])
        elif t == ')':
            group = stack.pop()
            stack[-1].append(group)
        else:
            stack[-1].append(t)
    if len(stack) != 1:
        raise ValueError('unclosed expression')
    return stack[0]


def name(x):
    return 'v' + re.sub('[^A-Za-z0-9]', lambda m: f'_{ord(m[0]):x}_', x)


def app(f, args):
    return '(' + ' '.join([f, *args]) + ')'


def ty(t):
    if isinstance(t, str):
        return t if t in ('Bool', 'Int', 'Nat') else name(t)
    if t[0] == '=>':
        return '(' + ' → '.join(map(ty, t[1:])) + ')'
    return app('List' if t[0] == 'list' else name(t[0]), map(ty, t[1:]))


def bind(xs):
    return ' '.join(f'({name(x)} : {ty(t)})' for x, t in xs)


def params(xs):
    return ' '.join(f'{{{name(x)} : Type}} [DecidableEq {name(x)}]' for x in xs)


def par(e):
    return e[1:] if e and e[0] == 'par' else ([], e)


def quantify(xs, body):
    return f'(∀ {xs}, {body})' if xs else body


class Tip:
    def __init__(self):
        self.ctors = {}
        self.rules = []
        self.types = []
        self.equations = []
        self.functions = []
        self.conditional = False
        self.default = False
        self.inline_fail = False

    def polymorphic(self, ps):
        extra = ' '.join(f'[Inhabited {name(x)}]' for x in ps) if self.default else ''
        return params(ps) + extra

    def atom(self, x):
        if x in ('true', 'false', '_'):
            return x
        if x.isdigit():
            return f'({x} : Int)'
        return self.ctors.get(x, name(x))

    def term(self, e, prop=False):
        def boolean(p):
            return p if prop else f'(decide {p})'

        if isinstance(e, str):
            return self.atom(e)
        op, *args = e
        if op == 'par':
            return quantify(self.polymorphic(args[0]), self.term(args[1], True))
        if op in ('forall', 'exists', 'lambda'):
            x, body = args
            if op == 'lambda':
                return f'(fun {bind(x)} => {self.term(body)})'
            return f"({'∀' if op == 'forall' else '∃'} {bind(x)}, {self.term(body, True)})"
        if op == 'match':
            x, alts = args
            out = f'(match {self.term(x)} with'
            for pat, body in alts:
                if isinstance(pat, list):
                    pat = ' '.join([self.atom(pat[0]), *map(name, pat[1:])])
                else:
                    pat = self.atom(pat)
                out += f' | {pat} => {self.term(body, prop)}'
            return out + ')'
        if op == 'let':
            # In mul3 the shared recursive branch is used only after
            # excluding the all-one case. Move it under that match.
            if self.inline_fail and len(args[0]) == 1 and args[0][0][0] == 'fail':
                value = self.term(args[0][0][1])
                return re.sub(r'\bvfail\b', lambda _: value, self.term(args[1], prop))
            return '(' + ''.join(f'let {name(k)} := {self.term(v)}; ' for k, v in args[0]) + self.term(args[1], prop) + ')'
        if op == '_':
            if args[0] == 'undefined':
                return f'(default : {ty(args[1])})'
            types = [ty(t) for t in args[1:]]
            if args[0] not in self.ctors:
                types = [v for t in types for v in [t, 'inferInstance']]
            return app('@' + self.atom(args[0]), types)
        if op == '@':
            return app(self.term(args[0]), map(self.term, args[1:]))
        if op == 'ite':
            c, a, b = args
            return f'(if {self.term(c, True)} then {self.term(a, prop)} else {self.term(b, prop)})'
        if op in ('=', 'distinct', '<', '>', '<=', '>='):
            sym = {'distinct': '≠'}.get(op, op)
            a, b = args
            return boolean(f'({self.term(a)} {sym} {self.term(b)})')
        if op in ('and', 'or', '=>', 'not'):
            if not prop and op in ('and', 'or', 'not'):
                if op == 'not':
                    return f'(!{self.term(args[0])})'
                return '(' + (' && ' if op == 'and' else ' || ').join(map(self.term, args)) + ')'
            sym = {'and': '∧', 'or': '∨', '=>': '→', 'not': '¬'}[op]
            if op == 'not':
                return boolean(f'(¬ {self.term(args[0], True)})')
            return boolean('(' + f' {sym} '.join(self.term(x, True) for x in args) + ')')
        if op in ('+', '-', '*', 'div', 'mod'):
            sym = {'div': '/', 'mod': '%'}.get(op, op)
            if len(args) == 1:
                return f'(-{self.term(args[0])})'
            return '(' + f' {sym} '.join(map(self.term, args)) + ')'
        return app(self.atom(op), map(self.term, args))

    def datatype(self, d, spec):
        ps, ctors = par(spec)
        if d == 'Nat':
            for c, *fields in ctors:
                self.ctors[c] = 'Nat.succ' if fields else 'Nat.zero'
            return ''
        if d == 'list':
            self.ctors.update(nil='List.nil', cons='List.cons')
            return ''
        out = f'inductive {name(d)} ' + ' '.join(f'({name(p)} : Type)' for p in ps) + ' where\n'
        for c, *fields in ctors:
            self.ctors[c] = name(d) + '.' + name(c)
            out += f'  | {name(c)} {bind(fields)}\n'
        if d == 'Seq':
            # Polymorphic recursion changes the element type at every step.
            out = 'inductive vSeq : Type → Type 1 where\n'
            for c, *fields in ctors:
                out += f'  | {name(c)} {{va : Type}} {bind(fields)} : vSeq va\n'
        return out if self.conditional else out + '  deriving DecidableEq\n'

    def function(self, sig, body):
        f, *spec = sig
        ps, (xs, result) = par(spec[0] if len(spec) == 1 else spec)
        if f == 'maximum-maximum1' and ps == ['t']:
            def specialize(x):
                return list(map(specialize, x)) if isinstance(x, list) else 'Int' if x == 't' else x
            ps, xs, result = [], specialize(xs), specialize(result)
        if self.conditional:
            ds = (self.polymorphic(ps) + ' ' + bind(xs)).strip()
            self.functions.append(f'({name(f)} : {quantify(ds, ty(result))})')
            actual = [v for t in ps for v in [name(t), 'inferInstance']]
            actual += [name(x) for x, _ in xs]
            left = app('@' + name(f), actual)
            self.equations.append(quantify(ds, f'({left} = {self.term(body)})'))
            return ''
        self.inline_fail = f in ("mul3", "mul3acc")
        self.rules.append(name(f))
        out = f'def {name(f)} {self.polymorphic(ps)} {bind(xs)} : {ty(result)} := {self.term(body)}\n'
        if f in ('mul3', 'mul3acc'):
            for i in (2, 3, 4):
                out = out.replace(f'match vx{i} with', f'match h{i} : vx{i} with')
            out += 'termination_by sizeOf vx + sizeOf vy + sizeOf vz\ndecreasing_by all_goals simp_all +arith <;> omega\n'
        if f == 'primEnumFromTo':
            out += 'termination_by (vy - vx + 1).toNat\ndecreasing_by omega\n'
        if f in ('lmerge', 'interleave', 'merge') and len(xs) == 2:
            out = out.replace('match vx with', 'match hx : vx with').replace('match vy with', 'match hy : vy with')
            out += 'termination_by sizeOf vx + sizeOf vy\ndecreasing_by all_goals simp_all +arith; all_goals omega\n'
        return out

    def emit(self, commands):
        out, premises = [], []
        for cmd, *args in commands:
            if cmd == 'declare-datatype':
                out.append(self.datatype(*args))
            elif cmd == 'declare-sort':
                self.types.append(args[0])
                out.append('variable ' + params([args[0]]) + '\n')
            elif cmd == 'declare-const':
                self.default = True
            elif cmd == 'define-funs-rec':
                group = ''.join(self.function(s, b) for s, b in zip(*args, strict=True))
                if group:
                    out.append('mutual\n' + group + 'end\n')
            elif cmd.startswith('define-fun'):
                out.append(self.function(args[:-1], args[-1]))
            elif cmd == 'assert':
                premises.append(self.term(args[0], True))
            elif cmd == 'prove':
                goal = self.term(args[0], True)
            else:
                raise ValueError(cmd)
        prop = quantify(' '.join(self.functions), ' → '.join([*self.equations, *premises, goal]))
        return ''.join(out) + 'def problem : Prop := ' + quantify(params(self.types), prop) + '\n'


EQUATIONAL = set(Path(__file__).with_name('equational.txt').read_text().split())


def key(path):
    return path.parent.name + '/' + path.stem


def render(path):
    tr = Tip()
    tr.conditional = key(path) in EQUATIONAL
    body = tr.emit(parse(path.read_text()))
    ns = 'Case' + name(key(path))
    return f'namespace {ns}\nopen scoped Classical\n{body}end {ns}\n', ns, tr.rules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path, help='checkout of tip-org/benchmarks')
    args = parser.parse_args()
    directory = Path(__file__).resolve().parents[2] / 'LithiumBench/TIP'
    sources = sorted((args.checkout / 'benchmarks').glob('*/*.smt2'))
    if len(sources) != 560 or not EQUATIONAL <= set(map(key, sources)):
        parser.error('expected TIP revision bace5b2f0e45d526ec82ce5de6b25fe024984161')
    directory.mkdir(exist_ok=True)
    (directory / 'LICENSE').write_text((args.checkout / 'LICENSE').read_text())
    index = ['case\tencoding\tmodule\tline']
    for family in sorted({p.parent for p in sources}):
        cases = [p for p in sources if p.parent == family]
        for start in range(0, len(cases), 10):
            module = f'{family.name.capitalize()}{start // 10:02}.lean'
            out = ('-- Generated by experiments/induction/corpus.py from TIP. See LICENSE.\n'
                   'set_option linter.all false\nset_option maxHeartbeats 600000\n')
            for path in cases[start:start + 10]:
                body, _, _ = render(path)
                mode = 'equations' if key(path) in EQUATIONAL else 'definitions'
                index.append(f'{key(path)}\t{mode}\t{module}\t{len(out.splitlines()) + 2}')
                out += f'\n-- TIP {key(path)}\n' + body
            (directory / module).write_text('\n'.join(line.rstrip() for line in out.splitlines()) + '\n')
    (directory / 'index.tsv').write_text('\n'.join(index) + '\n')


if __name__ == '__main__':
    main()
