# Kernel-checked integer-geometry lemmas

Lean 4.33.1, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 (the current LTS-pinned environment when verified). All seven modules compile in order, with no sorry or added axioms. The verification logs contain SHA-256 and exact axiom lists.

- IntegerDeterminant: ordered projection determinant bound; forbidden triangle and opposite diagonal pairs directly for H2.
- MonotoneTurn: independent finite-order turning-point lemma, mediant arithmetic, determinant identity.
- MixedPairs: mixed-signed vectors force a determinant triple; absence of bad triples forces pair-cross rectangles with a unit side.
- MonotoneCuts: finite rational lower/upper cut maxima either give a bounded integer mediant normal or a determinant witness.
- GridIntegerBridge: full **iff** of WidthGood with absence of determinant triples and thin rectangles; Helly-four theorem.
- H2ClassBridge: exact natural-point class predicate from the existing LTS R1.H2 is equivalent to the integer obstruction predicate; family-level equivalence.
- HellySharp: explicit unit 2×2 block has no width normal but every ≤3 subset has one.

In a checkout of the pinned Mathlib with its dependencies and caches installed, set FORMAL to the absolute directory containing these .lean files. From the Mathlib checkout:

```sh
export LEAN_PATH="$FORMAL"
for f in IntegerDeterminant MonotoneTurn MixedPairs MonotoneCuts GridIntegerBridge H2ClassBridge HellySharp; do
  lake env lean --root="$FORMAL" -o "$FORMAL/$f.olean" "$FORMAL/$f.lean" || exit 1
done
```

The exact class characterization removes all normal-selection variables from the combinatorial formulation. It does NOT prove the chromatic number or solve Keller's conjecture. Existing R1.H1 is merged; R1.H2 remains open. A new reduction submission was not made while the desk returned steps_paused.
