# Discovering inductive lemmas with `lithium_horn`

The tactic uses Lean’s arithmetic solver to discover a relation between numeric observations of one recursive input. Lean extracts the transitions, checks the suggested lemma by induction, and uses it to prove the goal. Lithium can ask Inox for concrete inputs that distinguish a plausible invariant from a valid one.

The most useful cases are those where the target hides the induction invariant. A threshold on the cost of a tree traversal needs a relation between two counts. A nonnegativity proof for a sum needs a bound on its increments. An invariant that holds for cheap execution paths can fail on an expensive path even when the requested budget holds.

## Quick start

Use Lean 4.37.0. Set `lithium.horn.unroll` to zero for a purely Lean run. For optional counterexample feedback, put Inox and Z3 on PATH. Inox must support `--unroll-bound` and `--model-format=smtlib`.

```sh
lake build Lithium.Horn LithiumBench
lake env lean experiments/induction/horn/Discover.lean
lake env lean -Dlithium.horn.trace=true experiments/induction/horn/Discover.lean
```

Here is a standalone example with one numeric input. The tactic finds both `fuel n` and `n` in the goal.

```lean
import Lithium.Horn

def fuel : Nat → Nat
  | 0 => 3
  | n+1 => fuel n + 2

theorem fuelCap (n : Nat) : fuel n ≤ 17 ↔ n ≤ 7 := by
  lithium_horn n [fuel]
```

The predicate inferred in the test run included `fuel n = 2*n + 3`. Once Lean proves that equation by induction, arithmetic settles the threshold. The same relation explains every other threshold for this function. This tactic uses the lemma locally.

## From discovery to a source proof

Use `lithium_horn? n [fuel]` in place of `lithium_horn n [fuel]` to request a **Try this** replacement in the editor. The replacement includes the invariant and its induction proof. Lean reparses and runs the displayed code before offering it. For a conjunction the tactic also tries to prove and apply the first conjunct alone. The default replay uses core Lean tactics. If you specify a custom `replay_by` block, the suggestion retains that block and its dependencies.

Here is the fuel suggestion with formatting simplified. Accepting the suggestion removes the discovery call. To reuse the result across many theorems, move the local `have` to a named theorem.

```lean
theorem savedFuel (n : Nat) : fuel n ≤ 17 ↔ n ≤ 7 := by
  have invariant : ∀ k : Nat, (fuel k : Int) = 2 * (k : Int) + 3 := by
    intro k
    induction k <;> simp only [fuel] at * <;> omega
  have := invariant n
  omega
```

Even before you accept a suggestion, the tactic saves a successful predicate under `.lake/lithium-horn/` when the current directory contains `.lake`. The key hashes the constructor transitions, excluding the requested bound. This lets another bound reuse the same relation. A cache hit skips synthesis but repeats induction and the final arithmetic proof. Files contain restricted predicate data. A stale, malformed or insufficient candidate cannot close a goal and normal search resumes. The cache holds one candidate per key and can be discarded at any time. Keep source proofs in version control for durable replay.

[Suggest.lean](Suggest.lean) demonstrates this on TIP prod/prop_01. The supplied successor lemma corresponds to the companion prod/lemma_01. Run the replay test for cold discovery, warm reuse, standalone compilation without importing Lithium, and recovery from false cached predicates.

```sh
lake build Lithium.Horn LithiumBench.TIP.Prod02 LithiumBench
lake env lean -Dlithium.horn.unroll=0 experiments/induction/horn/Suggest.lean
python3 experiments/induction/horn/check_suggestions.py
```

## Native Horn solving

[Native.lean](../../../Lithium/Horn/Native.lean) implements bounded predicate abstraction for one joint relation. It operates directly on the encoder's clauses. No solver process or SMT-LIB round trip is required. The trace still prints an SMT-LIB rendering for inspection.

- Evaluate ground bases and one recursive step with numeric payloads set to zero. Include any concrete tuples supplied by Lithium. A line through two points suggests a candidate equality. Points on just one side suggest a bound. Integer cross multiplication avoids rounding slopes. The target itself and lower bounds from initial values provide further candidates.
- For each candidate, ask Lean's `omega` to refute a violation of each constructor clause, with the candidate assumed on each child. Check learned tuples and the implication to the goal. This uses fresh symbolic variables and no hypotheses from the user’s goal. Samples only select templates.
- If simple candidates fail, use Houdini elimination on up to twelve predicates. Assume their conjunction at each child. Remove predicates that cannot be established for every transition and repeat until the set stabilizes. The surviving conjunction must imply the requested property.
- Return unknown when the search cannot establish a sufficient relation. This is a restricted core of Horn solving. It lacks general interpolation, disjunctive predicate generation, multiple interacting relation symbols and general nonlinear arithmetic. Lean's heartbeat budget bounds the computation.

The `solvent` example shows why the elimination step matters. Income and expense both change by the same arbitrary signed amount. Sampling a zero payload suggests that each rate has a lower bound. A negative input breaks both guesses. The symbolic checks discard them and keep `income xs = expense xs + 1 ∧ 0 ≤ balance xs`. The first conjunct supplies the fact needed for the induction step of the second.

## How the search works

1. **Choose observations.** The argument before the brackets is the induction variable. Lean finds numeric subexpressions of the target that depend on that variable. Order determines the columns of one relation. Use `tracking [extra t]` after the rules to include a further numeric term explicitly.
2. **Extract equations.** Lean instantiates every constructor with fresh fields, then uses the bracketed definitions and proved lemmas as `simp only` rules. It also simplifies each measure on each child. Every occurrence on the same child shares a column. Calls on different children get distinct tuples. Numeric dependencies on a single child can add new columns, up to eight automatically added measures. Arithmetic, comparisons, casts, guards and truncated natural subtraction reuse Lithium's translator.
3. **Ask a smaller question first.** Keep the base constructors and the first recursive constructor. When possible, replace all but its last recursive child by a ground base case. This can make a branching problem linear. It omits behaviors, so its model is just a candidate. If the small and full queries coincide, submit the query once.
4. **Replay in Lean.** Map predicate arguments back to Lean terms by position. Build Lean expressions for the supported operations. Natural measures are cast to integers before interpreting signed arithmetic. The default proof uses structural induction, simplification, case splitting and `omega`. A second proof uses `omega` with the instantiated lemma to close the original goal. If either fails, restore the proof state.
5. **Learn from a rejected proposal.** For a closed candidate with one input, ask bounded Lithium to refute it. Evaluate all measures on a confirmed witness and add the resulting tuple as a ground Horn fact. This excludes the rejected model from the next query. If feedback is unavailable or exhausted, try the full set of constructor clauses. An unsuccessful final attempt can ask Lithium to refute the original goal, including its local hypotheses.

The [encoder](../../../Lithium/Horn/Encode.lean), [model reader](../../../Lithium/Horn/Model.lean) and [search procedure](../../../Lithium/Horn.lean) are Lean modules. The `Solver` argument of `search` allows alternative providers and offline replay tests. Importing `Lithium` alone keeps the standalone counterexample API.

## Examples and benefits

The [integration examples](Discover.lean) exercise the native solver. Use `-Dlithium.horn.cache=false` to force fresh discovery.

### Keep correlated measurements together

For a tree with payloads, `emitted t` is the benchmark definition `len (flatten t)`. The traversal visits every node and every empty subtree.

```lean
theorem capacity (t : Tree Unit) : visits t ≤ 101 ↔ emitted t ≤ 50 := by
  lithium_horn t [visits, emitted, len, flatten, lenCat]
```

The supplied `lenCat` lemma rewrites the length of concatenation. The resulting clauses are equivalent to the following equations, with the columns in goal order.

```text
S(1, 0)
S(v₁, e₁) ∧ S(v₂, e₂) → S(v₁ + v₂ + 1, e₁ + e₂ + 1)
S(v, e) ∧ ¬(v ≤ 101 ↔ e ≤ 50) → false
```

The first query specializes the left child to `(1, 0)`. The native solver finds `v - 2*e = 1`. Lean proves it for **both arbitrary children**, where adding the two child equations and accounting for the parent gives exactly the needed result. No example trees, cost coefficients or transition formulas are supplied to the tactic. Independent summaries would permit combining a traversal with zero outputs and a different traversal with 127 visits. [Replay.lean](Replay.lean) rules out that combination and exhibits a tree showing why the bound 100 fails.

### Discover a missing measure

```lean
def delta : List Int → Int
  | [] => 2
  | _ :: xs => delta xs + 1

def total : List Int → Int
  | [] => 0
  | _ :: xs => total xs + delta xs

theorem total_nonneg (xs : List Int) : 0 ≤ total xs := by
  lithium_horn xs [total, delta]
```

Induction on `0 ≤ total xs` leaves the sign of `delta xs` open. The encoder finds that call in the cons equation, enlarges the relation to `(total, delta)`, and derives the step `(s, d) ↦ (s+d, d+1)`. Lean proposes `0 ≤ total xs ∧ 2 ≤ delta xs`. A single induction proves both bounds. The caller supplies the definition of `delta` without guessing the strengthening.

### Preserve guards across three measures

The `partition` theorem counts positive and nonpositive elements of an integer list. Both conditionals mention the same head `x`. The transition is

```text
(p, q, n) ↦ (if 0 < x then p+1 else p,
             if x ≤ 0 then q+1 else q,
             n+1)
```

The solver can see why exactly one counter increases. The resulting model contains `p+q=n` and nonnegativity bounds. A template restricted to an affine function of one other measure would miss this three-way dependence.

### Distinguish a bad lemma from a bad specification

The `Path` example starts at cost 1. A cheap step costs 2 and an expensive one costs 3. Both increase size by one.

```lean
theorem budget (p : Path) : work p ≤ 4 ↔ size p ≤ 1 := by
  lithium_horn p [work, size]
```

| Stage | Observation |
| --- | --- |
| First query | The cheap step alone suggests that every one-step path costs 3. |
| Replay | Lean cannot prove this for the expensive constructor. |
| Bounded check | Inox returns `expensive stop`. Lean evaluates cost 4 and size 1. Both sides of the original equivalence are true. |
| Refinement | Add `(assert (summary 4 1))`. The next model gives `2*size+1 ≤ work ≤ 3*size+1`. |
| Final proof | Lean proves the revised bounds for every path and discharges the budget. |

The same file proves the result again with Inox disabled, using the full transitions. For the stronger claim `work p ≤ 2 * size p + 1`, the same input really does violate the goal. The example gives a direct Lean refutation. [Feedback.lean](../../../LithiumTest/Feedback.lean) separately checks the feedback channel with controlled proposals and live Inox.

### Combine structural lemmas with arithmetic

`sumReverseSort` asks whether reversing a list and insertion-sorting it give equal sums. Two supplied Lean lemmas state how sum distributes over concatenation and insertion. These rewrites reduce the operations to the paired transition `(a,b) ↦ (a+x,x+b)`. Lean checks the proposed equality by induction.

Direct Waterfall exhausted 1,000 attempts on this benchmark with definitions alone. The guided proof used two additional lemma statements. In [Waterfall.lean](Waterfall.lean), Waterfall proves each of them separately, and the Horn tactic handles the final induction. [Discover.lean](Discover.lean) supplies ordinary Lean proofs of both lemmas. This comparison demonstrates composition. It does not isolate a performance gain from Horn search. See the [benchmark methodology](../README.md) for the separate 26-case baseline.

## Options, tests and limitations

| Option | Default | Effect |
| --- | --- | --- |
| `lithium.horn.cache` | true | Read and record proven candidates under `.lake` |
| `lithium.horn.refinements` | 2 | Maximum concrete tuples added before trying all constructors |
| `lithium.horn.unroll` | 12 | Inox unfolding budget per query. Zero disables Inox for this tactic |
| `lithium.horn.trace` | false | Print measures, clauses, candidates and feedback |

The optional `replay_by` block replaces the induction proof of the candidate. [Waterfall.lean](Waterfall.lean) uses `waterfall (effort := 800) [cost, intLength]` here. The application step still uses `omega`. See the [Waterfall setup](../README.md#running-it) for the tested revision.

```sh
lake build LithiumTest.Horn LithiumBench.Probe  # offline, also run by CI
lake build LithiumTest                          # requires Inox and Z3
LEAN_PATH=/path/to/waterfall/.lake/build/lib/lean \
  lake env lean experiments/induction/horn/Waterfall.lean
```

The encoder targets one non-indexed, non-mutual datatype, direct recursive children, and `Nat` or `Int` observations. Payloads used in the arithmetic query must reduce to supported numeric or Boolean operations. Parameters and local hypotheses outside this fragment are not automatically generalized into relation arguments. Changing accumulators, nested recursion, uneliminated list operations, and growing measure dependencies can require supplied lemmas or a different induction. The model reader accepts integer constants, variables, unary minus, binary arithmetic with `+`, `-`, `*`, comparisons, conjunctions, disjunctions and negation. Unsupported responses can fail the tactic.

The solver supplies data only. The reader never elaborates solver text as Lean source. A timeout, an unknown result, a derivation of false in an abstract system, and an unsuccessful bounded search all leave the theorem unproved. The live examples printed only standard Lean axioms. [Offline tests](../../../LithiumTest/Horn.lean) exercise invalid and insufficient models, argument order, restoration after failure and the full branching fallback.

## Historical comparison with external Horn solvers

The following experiments predate the native solver. Eldarica and Z3 are needed only to reproduce the external comparisons below.

Eldarica synthesizes interpretations for unknown relation symbols. In predicate abstraction with CEGAR, it checks whether an abstract derivation of `false` is feasible. When it is infeasible, interpolation can identify additional predicates at the relevant relation symbols. The affine prototype tests concrete inputs against a candidate and fits new coefficients. The Horn approach can instead refine the state being summarized and synthesize guarded relations, inequalities and disjunctions. [Eldarica tool paper](https://www.cs.utexas.edu/~hunt/FMCAD/FMCAD18/papers/paper48.pdf) · [Disjunctive interpolation](https://lara.epfl.ch/~kuncak/papers/RuemmerETAL13DisjunctiveInterpolantsHornClauseVerification.pdf)

## Earlier pilot with hand-written tree summaries

A two-argument relation records the number of entries emitted by a traversal and the number of visits including empty subtrees. The base clause emits `(0, 1)`. The node clause combines the two child summaries and adds one to each count. For the asserted safety property, `sat` means there is an interpretation satisfying the clauses, including closure under the constructors and exclusion of the bad states. `unsat` means the clauses derive `false`. A derivation that relies on an overapproximation requires a concrete replay before reporting a counterexample to the original Lean property.

| Encoding | Result |
| --- | --- |
| Joint summary for full trees, bound 101 | Eldarica returned unknown with 10 seconds. Z3 returned sat with an 8-second limit. Its printed model was a conjunction of many threshold clauses. |
| Joint summary for full trees, bound 100 | Eldarica returned unknown with 10 seconds. Z3 returned unsat with an 8-second limit. |
| Independent projections, bound 101 | Eldarica derived false using `emitted(0)` and `visits(127)`. Both are individually reachable. Lean proves the pair is impossible for one tree. |
| Joint summary for spines, bound 101 | Eldarica returned sat with the compact relation `2*e - v = -1 ∧ e ≥ 0`. |
| Joint summary for spines, bound 100 | Eldarica returned unknown with 10 seconds. Lean checks a spine of length 50 as an actual counterexample. |

The spine transition adds `(1, 2)`. I chose it by hand. Its model is a candidate for the original branching recursion and needs to be rechecked against both recursive children. [Replay.lean](Replay.lean) proves exactly that and uses the relation for the corrected bound, the spurious pair, and the concrete counterexample. The Lean proof was reconstructed by hand with induction and `omega`. The run did not replay a solver certificate or automatically translate Lean into Horn clauses.

The fixture runs used Eldarica 2.3 from the local Inox assembly and Z3 4.13.3. From the Lithium checkout, use an Eldarica executable, or replace it with `java -cp /path/to/inox-assembly.jar lazabs.Main`.

```sh
eld -t:10 -ssol -cex experiments/induction/horn/tree-spine.smt2
eld -t:10 -ssol -cex experiments/induction/horn/tree-projections.smt2
z3 -T:8 experiments/induction/horn/tree-joint.smt2
z3 -T:8 experiments/induction/horn/tree-off-by-one.smt2
lake env lean experiments/induction/horn/Replay.lean
```

## Design considerations

- **Generate joint summaries from the stuck proof obligation.** Give a relation to each relevant recursive function or synchronized group of recursive calls. Start with measures the goal mentions. Retain shared input identity and branch guards where they matter. An infeasible derivation can suggest adding a missing measure, a phase predicate, or a relation between existing measures. The independent-projection fixture shows why keeping correlations matters. Work on difference predicates also uses relations on auxiliary numeric outputs to eliminate datatype arguments in CHCs. [Difference predicates](https://pmc.ncbi.nlm.nih.gov/articles/PMC7324141/)
- **Check models by constructor or recursive equation.** Convert each proposed Horn predicate into a Lean proposition and prove the base and recursive preservation obligations. Then prove that the predicate entails the original goal. Solver models may be tailored to one bound, so compactness and ease of replay matter independently of whether the Horn clauses were solved. Use bounded Lithium on candidate propositions or to search for concrete realizations of putative bad tuples. An unconfirmed result leaves feasibility open.
- **Keep invariant synthesis separate from bounded search.** A candidate is a predicate on symbolic arguments. A counterexample is an assignment of values to the problem's inputs. The two operations need different result types.

## Where Inox fits

The implementation uses Inox’s encoder as a reference for generating clauses in Lean. Inox remains the backend for `Lithium.Inox.findCounterexample`. The original Horn pilot communicated directly with Eldarica using SMT-LIB. The native solver operates on the Lean representation of the clauses. This keeps the induction scheme, the mapping from relation arguments to Lean terms, refinement decisions and all proof obligations in Lean.

### What the existing encoder does

For a recursive definition `f x = ...`, Inox introduces a graph predicate `F(x, result)` for each typed instance of the function. It replaces a recursive call `f y` by a fresh variable `r` with premise `F(y, r)`. It carries guards for branches and let bindings, generates clauses for transitively called definitions, and adds a clause deriving false from the counterexample condition. For example, the nonnegative part of [spine.tip](spine.tip) can be summarized as follows, omitting intermediate predicates.

```text
V(0, 1)
V(n, v) ∧ n ≥ 0               → V(n+1, v+2)
V(n, v) ∧ n ≥ 0 ∧ ¬(v ≤ 101 ↔ n ≤ 50) → false
```

A satisfying Horn interpretation covers every reachable pair and excludes the bad pairs. The original TIP query asks for a bad input, so Inox reports `unsat`. Its [invariant solver](https://github.com/epfl-lara/inox/blob/300008a05a18433b69340b4119bf00fc5bb9bd09/src/main/scala/inox/solvers/invariant/InvariantSolver.scala#L822-L860) discards the predicate model and can return an empty program model in the opposite direction. The [Eldarica adapter](https://github.com/epfl-lara/inox/blob/300008a05a18433b69340b4119bf00fc5bb9bd09/src/main/scala/inox/solvers/smtlib/EldaricaInterpreter.scala#L155-L164) also substitutes an empty model because its model parser is disabled.

I ran the following query with both `inv-eld` and `inv-z3` at that Inox revision. Both printed `unsat`. Changing 101 to 100 gave `unknown` with Eldarica and `sat` followed by `()` with Z3. Neither supplied the witness `n = 50`.

```sh
inox --solvers=inv-eld --timeout=4 --model-format=smtlib experiments/induction/horn/spine.tip
```

If we want to reuse the Scala encoder for more complex programs later, a small extension could export its clauses **before solving**, together with a table from predicate symbols to typed function identifiers and ordered argument/result positions. Lean could send those clauses to the same external solver. Lean would still have to choose which calls to combine. Encoding `emitted(t)` and `visits(t)` separately retains the shared `t` in the graph predicates, but projecting it away independently loses the correlation. Lean can instead generate a joint predicate before dropping the tree argument.
