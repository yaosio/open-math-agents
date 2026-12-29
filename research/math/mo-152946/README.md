# Multiplicative arithmetic derivation (MO 152946)

Original conjecture: <https://lefttosolve.com/p/mo-152946>. Work here does **not** settle it.

- [Finite plateau construction](notes/FINITE-PLATEAUS.md): ordinary proof of arbitrary finite schedules of new permanent prime factors in an even two-adic plateau, with eventual stabilization; a structural obstruction to local impossibility arguments.
- [Lean certificate](source/PlateauActivation.lean): a concrete activation example, checking all three exact transitions and the two-adic plateau, using only the usual Lean axioms. Check output: [lean-check.txt](certificates/lean-check.txt).
- [Python verifier](source/plateau_activation.py) and [certificate](certificates/plateau-activation.json): independently inspectable factored states. Huge integers never need to be expanded.
- [Lean source generator](source/make_plateau_lean.py): run from the source directory.

The infinite escaping trajectory question remains open. The construction varies the initial integer with the finite schedule and cannot establish infinite escape by compactness.

- [Global jump budget](notes/GLOBAL-JUMP-BUDGET.md): in a hypothetical individually bounded escaping even plateau, jumps above any fixed threshold account for a positive fraction of all logarithmic growth. The periodic-barrier lemma used in the argument is [Lean checked](source/PeriodicBarrier.lean).
