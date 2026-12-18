# TIP in Lean

[index.tsv](index.tsv) maps all 560 [TIP inputs](https://github.com/tip-org/benchmarks/tree/bace5b2f0e45d526ec82ce5de6b25fe024984161/benchmarks) to the corresponding Lean file and line. Each namespace contains its own `problem : Prop`. The original false properties retain their polarity. The 68 cases under `false/` are intended for counterexample finding.

408 cases use Lean definitions. For 152 cases the conjecture is conditional on the source function equations. These include unproved termination conditions, nonstructural recursion and noncomputable definitions. The latter group is suitable for studying equational reasoning, and should be reported separately. Even inconsistent equations could make such an implication vacuous. Neither typechecking nor this translation proves a conjecture.

The generator maps Peano datatypes to Nat, polymorphic lists to List, and integers to Int. It uses Lean's integer division and remainder conventions including at zero. Polymorphic arguments carry DecidableEq. The two list lookup examples represent undefined elements by an Inhabited default. Graph examples specialize the polymorphically declared integer comparison helper to Int. The nonregular Seq datatype uses a type index. The shared failure expression in ternary multiplication is inlined at the branches that use it to expose decreasing calls.

From the repository root, regenerate with the pinned checkout and check all modules with Lean 4.37.

```sh
python3 experiments/induction/corpus.py /path/to/tip-benchmarks
find LithiumBench/TIP -name '*.lean' -print0 | xargs -0 -n1 -P4 lean
lake build LithiumBench.Probe Lithium.Horn LithiumBench.TIP.Prod02
python3 experiments/induction/run.py --tip definitions false/productive_use_of_failure_drop_idem
python3 experiments/induction/run.py --tip definitions --mode horn --logs /tmp/horn-results prod/prop_01
lake env lean experiments/induction/horn/Suggest.lean
```

The runner accepts `--tip definitions`, `--tip equations` or `--tip all`. Omit case names to run the selected group. Each attempt runs separately. Horn mode tries data binders with the local definitions as simplification rules. Failures can reflect unsupported inputs, missing lemmas or resource limits. For example, the guided [suggestion example](../../experiments/induction/horn/Suggest.lean) adds a proved successor lemma for the addition in prod/prop_01. The original 26-case pilot is a separate sample with overlapping problems. Its two OEIS cases are opt-in by name.
