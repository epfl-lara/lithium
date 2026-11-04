/-!
# S-expressions

A minimal representation, printer and parser for the SMT-LIB/TIP text that
Lithium exchanges with external tools.
-/

namespace Lithium


inductive SExp where
  | atom (s : String)
  | list (xs : List SExp)
deriving Inhabited, BEq, Repr

partial def SExp.toString : SExp → String
  | .atom s => s
  | .list xs => "(" ++ " ".intercalate (xs.map SExp.toString) ++ ")"

instance : ToString SExp := ⟨SExp.toString⟩

def sapp (f : String) (args : List SExp) : SExp :=
  if args.isEmpty then .atom f else .list (.atom f :: args)

partial def tokenize (cs : List Char) (cur : String) (acc : Array String) : Array String :=
  let flush (acc : Array String) := if cur.isEmpty then acc else acc.push cur
  match cs with
  | [] => flush acc
  | c :: rest =>
    if c == '(' || c == ')' then tokenize rest "" ((flush acc).push c.toString)
    else if c.isWhitespace then tokenize rest "" (flush acc)
    else if c == ';' then tokenize (rest.dropWhile (· != '\n')) "" (flush acc)
    else tokenize rest (cur.push c) acc

mutual
partial def parseOne : List String → Except String (SExp × List String)
  | [] => .error "unexpected end of input"
  | "(" :: rest => parseList rest #[]
  | ")" :: _ => .error "unexpected ')'"
  | t :: rest => .ok (.atom t, rest)

partial def parseList (toks : List String) (acc : Array SExp) : Except String (SExp × List String) :=
  match toks with
  | ")" :: rest => .ok (.list acc.toList, rest)
  | [] => .error "unclosed '('"
  | _ => do
    let (e, rest) ← parseOne toks
    parseList rest (acc.push e)
end

partial def parseAll (toks : List String) (acc : Array SExp := #[]) : Except String (Array SExp) :=
  if toks.isEmpty then .ok acc else do
    let (e, rest) ← parseOne toks
    parseAll rest (acc.push e)

def parseSExps (s : String) : Except String (Array SExp) :=
  parseAll (tokenize s.toList "" #[]).toList

end Lithium
