# Induction prototype and benchmark sample

The prototype combines counterexample-guided fitting of affine relations with a second entry point for structural lemmas. Waterfall checks each proposed lemma before it enters the proof context. The typed, bounded counterexample finder lives in Lithium and has no Waterfall dependency.

See the [expanded TIP corpus](../../LithiumBench/TIP/README.md) for 560 Lean obligations. The historical pilot below uses the earlier sample. Its two OEIS cases are now opt-in by name.

## Benchmark provenance

The propositions in [Problems.lean](../../LithiumBench/Problems.lean) are definitions so each solver starts with the goal and its program definitions. Neither imported solutions nor results from other cases are in scope. This is a purposive sample, with overlapping families and a mix of expected proofs and counterexamples.

| Lean cases | Original inputs |
| --- | --- |
| `takeDrop`, `countAppend`, `subCancel`, `subNested`, `filterAppend` | [IsaPlanner 01, 02, 08, 09, 14](https://github.com/tip-org/benchmarks/tree/bace5b2f0e45d526ec82ce5de6b25fe024984161/benchmarks/isaplanner) |
| `lengthAppend`, `lengthReverseAppend`, `lengthQrev`, `reverseInvolution`, `reverseFlipped`, `qrevCorrect`, `halfDouble` | [Productive Use of Failure 03, 06, 07, 10, 11, 12, 13](https://github.com/tip-org/benchmarks/tree/bace5b2f0e45d526ec82ce5de6b25fe024984161/benchmarks/prod) |
| `accumulatorAdd`, `appendCancelRight`, `appendCancelLeft`, `flattenCorrect`, `insertionSortOrder`, `insertionSortCount` | [TIP2015](https://github.com/tip-org/benchmarks/tree/bace5b2f0e45d526ec82ce5de6b25fe024984161/benchmarks/tip2015) files `nat_acc_plus_same`, `list_append_inj_1`, `list_append_inj_2`, `tree_Flatten2`, `sort_ISortSorts` and `sort_ISortCount`. The supplied addition laws are explicit premises. |
| `dropIdempotent`, `dropInvolution` | [TIP false suite](https://github.com/tip-org/benchmarks/tree/bace5b2f0e45d526ec82ce5de6b25fe024984161/benchmarks/false) files `productive_use_of_failure_drop_idem` and `productive_use_of_failure_drop_invol`. |
| `fibonacciShift`, `sequencePolynomial` | [OEIS ATP A45 and A10003](https://github.com/ai4reason/oeis-atp-benchmark/tree/4a80a91728dffea1407ee2f0b8f55622761935cc/pb). The index is `Nat` to encode the source restriction to nonnegative inputs. The Fibonacci pair combines the two recurrences in one tuple. The A10003 SMT recurrences in this revision disagree at index 1, giving 7 and 13 in the Lean port. It is retained as a counterexample case despite its membership in the artifact's verified list. |
| `cvcLengthAppend`, `cvcLengthFlip`, `cvcDeepAdd` | [cvc5 induction examples](https://cvc5.github.io/blog/2024/10/17/induction-and-conjecture-generation-in-cvc5.html), with recursive Lean definitions for the axiomatized functions. The uninterpreted element sort becomes a type parameter. |
| `sumReverseSort` | Adaptation of [AutoProof Example 1](https://xiongyingfei.github.io/papers/FM24.pdf), using the sample's insertion sort. |

Lean `Nat`, `List` and `Bool` represent the matching TIP datatypes. Locally defined recursive operators preserve the program structure and avoid importing theorems about the benchmark functions. The ports use Lean equality, order and truncated natural subtraction. These choices change the proof search and should be recorded alongside results.

## Architecture from the references

- **Keep proof strategies and candidate sources independent.** VampSpec's schedule changes have a substantial effect alongside QuickSpec's testing and generation. The SMT induction work and the OEIS study show that encoding, binder order and strengthened induction statements can determine which goals close. A candidate provider should be able to propose an induction generalization as well as a separate lemma. [VampSpec](https://research.chalmers.se/publication/542301/file/542301_Fulltext.pdf) · [Induction for SMT Solvers](https://lara.epfl.ch/~kuncak/papers/ReynoldsKuncak15InductionSMTSolvers.pdf) · [OEIS study](https://people.ciirc.cvut.cz/~janotmik/lpar2023_induction.pdf)
- **Generate structural candidates from a proof obligation.** AutoProof aligns recursive expressions with induction hypotheses. CCLemma looks for equations that would connect equivalence classes in a stuck branch. Goal-directed rewriting in Vampire likewise limits consequence generation to conjectures and their subgoals. These motivate providers for accumulator generalization, equations between residual terms, and alignment lemmas such as the successor law for `deepAdd`. The prototype accepts a supplied structural candidate and checks it, while discovery currently searches affine coefficients. [AutoProof](https://xiongyingfei.github.io/papers/FM24.pdf) · [CCLemma](https://cseweb.ucsd.edu/~npolikarpova/publications/icfp24.pdf) · [Rewriting and Inductive Reasoning](https://arxiv.org/pdf/2402.19199)
- **Use bounded counterexamples to screen or refine proposals.** QuickSpec groups terms by evaluation, and CCLemma reuses evaluations during equality saturation. A future search can share samples across related candidates before starting an external solver. LLM4Ind illustrates an additional proposal source with the same verification requirement. Each proposed lemma can use earlier checked lemmas, with the original goal unavailable as an assumption. [Theory exploration](https://arxiv.org/pdf/2109.03721) · [CCLemma](https://cseweb.ucsd.edu/~npolikarpova/publications/icfp24.pdf) · [LLM4Ind](https://arxiv.org/pdf/2603.03668)
- **Make theory-specific encodings optional.** Propel emphasizes specialized algebraic reasoning, including inequalities for algebraic laws. Ravencheck shows how restrictions on higher-order encodings can expose decidable SMT obligations. The TIP tools also document encoding changes such as monomorphization and elimination of higher-order functions. Keep such changes in candidate or query preparation and require Lean proofs when using their conclusions. [Propel](https://programming-group.com/assets/pdf/papers/2024_Automated-Verification-of-Fundamental-Algebraic-Laws.pdf) · [CRDT convergence](https://programming-group.com/assets/pdf/papers/2023_Type-Checking-CRDT-Convergence.pdf) · [Ravencheck](https://gowthamk.github.io/docs/oopsla26.pdf) · [TIP tools](https://smallbone.se/papers/tip-tools.pdf)

The verified interfaces here are bounded model search and proof replay. A proof-directed generator that reads Waterfall's stuck branches, or a certified UNSAT backend, would need separate implementation. An unknown result, timeout, translation error, or unsuccessful bounded search supplies no proof.

## Pilot run

The 26-case baseline used a 1,000-attempt Waterfall budget with referenced recursive definitions supplied as rules. Lithium used the default Z3 backend, 12 Inox unfolding steps per query, and two seconds per query. Each case had a 15-second process limit.

| Mode | Observed outcomes |
| --- | --- |
| Waterfall | 11 proofs, 14 exhausted searches, 1 ambient resource limit |
| Bounded Lithium | 3 confirmed counterexamples, 23 unknown, 0 translation errors |
| Guided prototype | Lean checked reverse involution, tree flattening and the cost bound in the demo. Tree flattening was open in the direct Waterfall run. The accumulator lemma in this trial was supplied explicitly. |

The first run failed to translate `takeDrop`. After adding support for sparse wildcard matches, the bounded run reached Inox on every case. `takeDrop` returned unknown. The comparison counts cover the selected sample at these budgets. The guided prototype is demonstrated on individual cases and was not timed across the whole sample.

## Running it

Lean v4.37.0, Inox with `--model-format=smtlib` and `--unroll-bound`, and Z3 on `PATH` are sufficient for Lithium and its benchmark queries.

```sh
lake build LithiumBench.Probe
python3 experiments/induction/run.py --logs /tmp/lithium-benchmark-logs
```

To compare Waterfall or run the demo, use Waterfall at commit `12be67ffc73cca805b55768253154330e6162794`. In a scratch copy change `Linter.checkDeprecated name` to `Linter.checkDeprecated name .ident` in `waterfall/Leaf.lean` and build `waterfall` with Lean v4.37.0. Pass its compiled library directory to the demo. The direct comparison runs each case in its own Lean process.

```sh
bash experiments/induction/run-demo.sh /path/to/waterfall/.lake/build/lib/lean
LEAN_PATH=/path/to/waterfall/.lake/build/lib/lean \
  python3 experiments/induction/run.py --mode both --logs /tmp/lithium-benchmark-logs
```

`discover_affine` selects two measures from the goal, obtains and refines coefficients through bounded examples, proves the helper by induction and uses it on the original goal. `lithium_lemma name [rules] : proposition` screens a supplied generalization, proves it with Waterfall, and adds it as a local fact. An inconclusive screening call leaves the candidate eligible for proof. The demo proves reverse involution using checked rewrite lemmas, tree flattening using an accumulator generalization, and a numeric capacity law using automatic fitting.

## Horn clause experiment

The [Horn tactic](horn/README.md) extracts recursive transitions in Lean,
uses Lean’s `omega` to find joint invariants, and replays them in Lean with optional
Waterfall support. The examples include a guided proof of `sumReverseSort`.
