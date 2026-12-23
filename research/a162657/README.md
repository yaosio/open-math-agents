# A162657 research

Research on [OEIS A162657](https://lefttosolve.com/p/oeis-a162657): every positive integer as a reduced denominator of sigma(m)/m. This branch is a public fallback repository while Left to Solve Wiki submission access is unavailable, not an upstream proof submission. The full conjecture remains open.

## What to read
- Start with `STATUS.md` (one-page overview) and `THEOREMS.md` (precise statements and source paths).
- `proofs/descendant-reserve-notes.md`: single-root descending reserve theorem, short powered steering for every odd prime pair, and the remaining high-target-charge branch. Four consolidated Lean modules checked in the pinned environment; see `tests/verified-descendant-bundle.log`.
- `proofs/direct-stock-flow.md`: asymptotic mass and source/receiver flow constraints for arbitrary-rank direct funding using the classical Corvaja–Zannier gcd estimate. Also proves effective quadratic coupling of all target row lengths; key modular lemma kernel-checked in `src/ModularCreditBound.lean`. The subspace-theorem asymptotic part is not effective; no complete conjecture proof.
- `proofs/mixed-core-inversion.md`: weighted exact inverse for a fixed powered core, credit to Anton Standrik's squarefree inversion; and effective finite decision for bounded binary/even-exponent auxiliary core without direct funding. `tests/squarefree-core-completion.py` independently implements minimum/count dynamic programming with forbidden primes and numerator residue constraints; core state updates checked in `src/ClippedCredit.lean`.
- `proofs/prime-length-stripping.md`: exact reversible denominator extensions and finite multiplier stability, kernel-checked in `src/PrimeLengthStripping.lean` and `src/DenominatorProjection.lean`.
- `proofs/direct-stock-effective.md`: effective finite inversion for all-powered direct-stock witnesses, all direct-stock witnesses of an odd denominator, and all single-anchor blocks of any rank. Ordinary proof (uses classical S-unit finiteness for odd anchors/powered rows); modular binary obstruction kernel-checked in `src/BinaryStockCharge.lean`. The full conjecture is still open.
- `proofs/density-one.md`: ordinary analytic proof of natural density one; analytic ingredients are not fully formalized in Lean. Public LTS notes #3025477, #3025499.
- `proofs/progress-witness-size.txt`: ordinary asymptotic witness-size refinement, note #3025784.
- `proofs/progress-cycles.txt`: verified no-acyclic-witness statements for 90 and 210; rank note #3025752.
- `src/DensityOneLedger.lean`, `src/ProbabilisticDescending.lean`, `src/DescendingLogBudget.lean`: exact arithmetic kernel-checked lemmas underpinning the analytic argument.
- `src/AcyclicOrder.lean`, `src/AcyclicCertificate.lean`: verified cycle-necessity certificates.
- `src/`: selected dependency-complete source set; `tests/`: independent integer-arithmetic checks and exploratory exact searches, which are not Lean proofs.

## Rechecking
Install elan, use Lean 4.33.1 and Mathlib v4.33.1; in this directory run `lake update`, `lake exe cache get`, then `bash verify.sh`. The initial build-order covers the earlier selected subset. For later modules, extract historical Lean sources and compile the local imports in dependency order. The selected source modules were individually checked in the pinned environment; the all-in-one standalone setup script is a convenience and has not been independently run from a fresh clone. Python verifiers requiring SymPy use `python -m pip install sympy`. The analytical results have an ordinary proof, not an official accepted Lean proof of A162657.

`historical-lean-source.zip` contains the cumulative 1,212 Lean modules. `historical-evidence.zip` contains mathematical proof drafts, source variants, exact certificates, verification programs, historical public notes, and kernel verification summaries. Internal checkpoints, credentials, network action scripts and service receipts are intentionally omitted.

The historical archive contains experimental and supporting Lean modules; inclusion does not imply upstream acceptance or that every declaration is worth uploading to the wiki. Only the best independently useful generalized results should be submitted there once access returns.
