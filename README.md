# Lithium

Lean 4 tooling for the [Inox](https://github.com/epfl-lara/inox) solver.

## `inox?`: counterexamples for Lean goals

`inox?` sends the current goal to Inox. If Inox finds a model of the negated
goal, the tactic maps the model back to Lean terms, re-checks it by
evaluation, and fails with the counterexample. Otherwise it leaves the goal
unchanged and reports what Inox found.

```lean
import Lithium

inductive Tree where
  | leaf
  | node (l : Tree) (v : Int) (r : Tree)

def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

def Tree.insert (t : Tree) (x : Int) : Tree :=
  match t with
  | .leaf => .node .leaf x .leaf
  | .node l v r =>
    if x < v then .node (l.insert x) v r
    else if x = v then t
    else .node l v (r.insert x)

example (t : Tree) (x : Int) : (t.insert x).size = t.size + 1 := by
  inox?
-- error: Inox found a counterexample:
--   t := Tree.leaf.node 0 Tree.leaf
--   x := 0
-- Confirmed by evaluation: the hypotheses hold and the goal is false.
```

### Requirements

- Lean 4.35.0 (core only, no Mathlib).
- An `inox` executable that supports `--model-format=smtlib`, and `z3` on the
  `PATH`. The Scala Native build of Inox (`cd native && sbt nativeLink` in the
  Inox repository) answers in tens of milliseconds; the JVM build works too
  (`set_option inox.cmd "java -jar /path/to/inox.jar"`) but takes about a
  second per call to start.

### Options

| Option | Default | Meaning |
| --- | --- | --- |
| `inox.cmd` | `inox` | command that runs Inox (split on spaces) |
| `inox.args` | `--solvers=smt-z3` | extra arguments for Inox |
| `inox.timeout` | `10` | Inox timeout in seconds |
| `inox.rounds` | `3` | models to try when one violates a dropped hypothesis |
| `inox.trace` | `false` | log the generated TIP problem and Inox's raw answer |

### Design

**Boundary.** The translation runs in Lean (MetaM), where `whnf`,
instance resolution, matcher unfolding and equation lemmas are available.
Inox receives a plain TIP script (SMT-LIB + `declare-datatypes`,
`define-funs-rec`, `datatype-invariant`, `lambda`/`@`), which it already
parses. Inox's only new job is printing models in SMT-LIB.

**Goal.** The goal and its local context are closed into one proposition,
then re-opened: type variables are instantiated with `Int` (a counterexample
for one instance refutes the ∀), instances are synthesised, propositions
become `assert`s, the rest become `declare-const`s. The negated goal is
asserted.

**Fragment.**
- Types: `Int`; `Nat` as `Int` plus `≥ 0` guards (on variables, quantifiers,
  and as datatype invariants on `Nat` fields); `Bool`/`Prop` as `Bool`;
  non-indexed inductives (incl. structures, nested and mutual), monomorphised
  at closed parameters (`List Int` ↦ `List_Int`); non-dependent function types.
  Proof fields are erased.
- Terms: propositional logic, `∀`/`∃`, `=`/`≠`/`↔`, `if`/`dite`, `decide`,
  Bool ops, `+ - * / %` with Lean semantics (truncated `Nat` subtraction,
  Euclidean `/` `%`, `x/0 = 0`), `min`/`max`/`toNat`/`natAbs`, `∈` on lists,
  constructors, projections, lambdas and application.
- `match` is translated by unfolding the matcher to `casesOn`, which becomes
  a TIP `match` (or `ite` for `Nat`/`Int`/`Bool`).
- Definitions (user and library, e.g. `List.reverse`, `List.take`) are
  translated from their `eq_def` lemma into `define-funs-rec`, monomorphised
  over type and instance arguments. Structural, well-founded and mutual
  recursion all work since `eq_def` hides the compilation. Typeclass methods
  are resolved by unfolding the instance. A constant without an equation is
  declared uninterpreted.
- Rejected with a message: indexed families, dependent fields/functions,
  `String`, `Char`, `Float`, `Fin`, `BitVec`, machine integers, `Array`,
  `Subtype`, quotients, inductive predicates. A hypothesis outside the
  fragment is dropped with a note.

**Models back.** Inox prints `((x v) ...)` with the TIP names Lean chose;
Lean keeps a table from TIP sort/constructor names to Lean constructors
applied to their parameters, and rebuilds values type-directed. Function
values come back as `lambda`/`ite` chains and become `fun a => if a = 1 then
… else …`.

**Trust.** Nothing on the counterexample path is trusted. The model is
substituted into every hypothesis and the goal, which are evaluated through
their `Decidable` instances (or by normalising both sides of an equation
without one). The verdict is "confirmed", "violates hypothesis h", or "not
checked". A model that violates a dropped hypothesis is blocked and Inox is
asked again (`inox.rounds`). `unsat` is reported as information only and the
goal is left open.

### Tests

`LithiumTest/` holds examples covering the fragment: a wrong binary search
tree specification, list append, reverse, `take` and `drop`, `map` with an
unknown function, a polymorphic goal, `Nat` sums and truncated subtraction,
Euclidean `/` and `%`, structures and `Option`, well-founded recursion, a
nested inductive with mutual recursion, and a dropped hypothesis. Each one
states whether a confirmed counterexample is expected. Run them with an
`inox` binary on the `PATH`:

```
lake build LithiumTest
```

### Next steps

1. Translate decidable propositions through their `Decidable` instance,
   which covers inductive predicates that come with a decision procedure.
2. Support `BitVec`, machine integers, `Fin`, `Char` and `String` through
   Inox's bit-vector and string theories.
3. Keep Inox's polymorphism instead of monomorphising, and use uninterpreted
   sorts for type variables instead of `Int`.
4. A certified mode that replays Inox's unrolling instances in Lean and
   closes the remaining ground goal with `grind`.
