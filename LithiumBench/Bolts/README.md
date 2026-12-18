# Compiler correctness and tree induction in Lean

Run from the repository root with Lean 4.37. The examples disable bounded
feedback and the invariant cache. They need no Inox, Eldarica or Waterfall.

```sh
lake build Lithium.Discover
lake env lean LithiumBench/Bolts/Compiler.lean
lake env lean LithiumBench/Bolts/Trees.lean
python3 LithiumBench/Bolts/replay.py
```

The Lean commands show the suggested tactics. In VS Code, accept a
**Try this** suggestion to record a proof in the source. The last command
replaces all 14 discovery calls with their printed proofs in
`.lake/bolts/{Compiler,Trees}.lean` and checks both files with only
`import Lean`. It overwrites those generated copies on each run.

## What the compiler experiment tests

[Compiler.lean](Compiler.lean) translates the
[Bolts expression compiler](https://github.com/epfl-lara/bolts/blob/3f8474eabcd71923091df4237a2e9b44c73befaf/expression-compiler/ExpressionCompiler.scala).
`Int32` models Scala `Int`. The machine takes the environment first, then
bytecode and stack. A failed pop returns `none`. The guards check the
original example (47), operand order for subtraction and both underflows.

Start with the statement a caller would use. It comes first in the file,
so the general theorem is unavailable to proof search.

```lean
theorem closed (env : Env) (e : Expr) :
    run env (compile e) [] = some [eval env e] := by
  lithium?
```

Direct induction gets stuck on a binary expression. While executing its
left child, the machine still has the right child's code and the final
operator to execute. While executing the right child, the left value is
already on the stack. Neither recursive call matches the empty-state
induction hypothesis.

The [discovery tactic](../../Lithium/Discover.lean) recognizes goals of
the form `machine code [] = some [value]` with list code and a list stack.
It tries a local lemma that threads an arbitrary suffix and stack through
the equation. Here is the suggested proof with names shortened.

```lean
  have spec : ∀ (rest : Code) (s : Stack),
      run env (compile e ++ rest) s = run env rest (eval env e :: s) := by
    intro rest s
    induction e generalizing rest s <;> simp_all [run, compile, eval]
  simpa [run] using spec [] []
```

This is a goal-shape heuristic. It assumes no law about the machine.
Lean checks both the strengthened conjecture and its specialization.
Different result encodings or argument orders may require an explicit
statement. The original Bolts specification also works directly.

```lean
theorem correct (env : Env) (e : Expr) (bs : Code) (s : Stack) :
    run env (compile e ++ bs) s = run env bs (eval env e :: s) := by
  lithium?
```

The two calls need no supplied definitions, associativity hints or
recursive lemma applications. Lean's simplifier already knows list append
associativity. Three `fail_if_success` controls check that induction with
the same simplification rules leaves goals when generalizing neither
parameter, only `bs`, or only `s`. Both parameters still need to vary
in the proof that succeeds.

## Which tree benchmarks are useful?

[Trees.lean](Trees.lean) contains 12 theorems. Nine use bare `lithium?`.
Three use `lithium? [...]` to select definitions or proved rewrite lemmas.
Every suggestion uses induction. These cases exercise structural reasoning
and provide no evidence of an advantage from numeric Horn search.

| Family | Obligations | Proof search |
| --- | --- | --- |
| Rope | Size, map preserves size, map commutes with flattening | Direct induction |
| Rope | Left and right folds agree with list folds | Generalize the polymorphic accumulator |
| Rope | Lookup agrees with list indexing | Generalize the index and supply size and list lemmas |
| Cached | Cached size agrees with list length | Supply the projection, validity and flattening definitions |
| Cached | Lookup agrees with list indexing | Generalize the index under the validity hypothesis and supply rewrite rules |
| Red-black | Size and membership agree with in-order traversal | Direct induction |
| Red-black | Ordered search agrees with membership | Induction and `grind` use the subtree ordering bounds |
| Red-black | Every path has the leftmost black height | Generalize the path, then split it into empty and nonempty cases |

For example, in `Rope.left_eq` the right child receives the result of
folding the left child. Generalizing only inductive data would miss
`z : β` because `β` is an arbitrary type. Discovery generalizes other
data parameters in the target, leaving functions such as the fold
operator fixed. In `RB.path_eq`, the next direction selects a child.
The balance hypothesis equates the two children's black heights.

These are selected, adapted obligations from the
[Bolts tree suite](https://github.com/epfl-lara/bolts/tree/3f8474eabcd71923091df4237a2e9b44c73befaf/data-structures/trees).

- `concrope/ConcRope.scala` supplies both kinds of concatenation node.
  Lookup returns an option for every natural index. The fold equations
  and map-to-list property are additional semantic tests.
- `simple-conc/SimpleConc.scala` supplies cached sizes and heights.
  A recursive validity premise replaces constructor preconditions.
  A malformed cache demonstrably sends index 1 to the wrong leaf.
- `redblack/RedBlackTree.scala` supplies the three colors, search and
  black balance. The ordering premise uses subtree bounds. An unordered
  example shows a missed key. The path theorem is an additional test
  using Boolean directions, defaulting to left once directions run out.

The selection omits updates, rebalancing, array-backed leaves and resource
bounds. The Lean adaptations retain upstream notices and the
[Apache 2.0 license](LICENSE).
