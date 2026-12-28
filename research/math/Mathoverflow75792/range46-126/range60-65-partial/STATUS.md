# Exponents 60–65: archived partial formalization

As of 2026-12-28 19:17 UTC, the ordinary exact arithmetic certificate was independently replayed (2,004 rows; 348,174 splits; 1,242 packed factor-family checks cover 319,177 splits; remaining 28,997 explicit split checks). The final replay took about 0.113 s. This is not a new numerical range result: He (arXiv:2308.10301v2, Appendix A.1) reported verification through exponent 126.

Lean verified the reusable weighted-family/lookup/strong-induction machinery, the universal modulus-243 envelope (separately archived in ../modular-bound), and the integrated `TreeFastBase.modBound` bridge with the standard axioms. TreeBatchSP00 and TreeBatchSP01 passed; the rest of the numerical batches and root remained unchecked when the run was stopped. This is **not** a complete Lean proof of the 60–65 hypothesis or an LTS submission.

Reproducibility: the archive contains generator scripts, small certificate inputs, generated Lean certificate tables and logs (large intermediate JSON rows are omitted; regenerate using scripts). Compile the previously archived Prepared243 modules first, then TreeCore, TreePrimes, TreeTables, TreeMeta0..6, TreeKeys0..3, TreeLookup, TreeFwd, TreeRev, TreeTab, TreeFastBase, TreeBatchSP00..18, TreeBatchFP00..17 and TreeBatchRoot in that dependency order (follow actual imports). Use pinned Lean 4.33.1 and Mathlib. No compiled artifacts or credentials are included.

The official linter limits each reduction hypothesis to 2,000 characters and proof files to 512 KiB; the large table-bearing reduction drafts were rejected by static lint. Do not treat locally checked drafts as submit-ready or attempt to evade the limits.

## Global assessment
The root conjecture is integer complexity ||2^n|| = 2n for every positive n. R2 needs a finite base up to 126 and two universal parity hypotheses beyond that. Completing this finite branch does not directly resolve either infinite hypothesis. An alternative accepted reduction R1.H2.R2 leaves one cofinal dyadic-neighbor lower bound. The wiki frontier on Dec 28 identifies that as the shortest route. At the owner's direction to focus on the original problem, the partial finite work is being archived rather than pursued range after range.
