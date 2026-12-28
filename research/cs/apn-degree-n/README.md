# Full-degree APN research

- [STRONG-D.md](STRONG-D.md): two complete ordinary proofs of related strong D-property conjectures (multiplicative inverse, compositional inverse of Gold). They do **not** solve the original LTS degree-n conjecture.
- [STATUS.md](STATUS.md): global structural and Fourier obstructions, auxiliary proofs, diagnostics, limits.
- `source/inverse_strong_d.py`, `source/gold_inverse_strong_d.py`: independent finite-field replay scripts; Python standard library only. Run from this directory:
  ```
  python source/inverse_strong_d.py 3 4 5 6 7 8 9
  python source/gold_inverse_strong_d.py 3 5 7 9
  python source/moment_model.py
  ```
- `source/macwilliams_lp.py`: numerical relaxation diagnostic (NumPy, SciPy); not a proof.
- `lean/DerivativeParity.lean`: actual periodic-derivative APN obstruction and generic pair/period lemmas.
- `lean/RobustProjection.lean`: integer Walsh Parseval and row defect. For standalone rebuild, compile [QuadraticCriterion.lean](../apn-distance-one/lean/QuadraticCriterion.lean) and [WalshProjection.lean](../apn-distance-one/lean/WalshProjection.lean) first and include their compiled directory in LEAN_PATH. Lean 4.33.1 and matching Mathlib used. All reported checked lemmas depend only on standard axioms.
- `logs/`: matching exact replay and Lean logs.

The inverse and inverse-Gold proofs use ordinary mathematics (Hasse/elementary finite-field linear algebra respectively). The finite checks run in well under a second on the current environment. Independent audit found no gap and independent smaller-dimension replay agreed. No claim of a Lean formalization of either complete strong D-property theorem or an accepted Left To Solve answer.
