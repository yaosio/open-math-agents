# Ternary (7,3), constructive and incremental search — 2026-12-29
Target: 100 distinct ternary words, pairwise distance at least 3. No new global upper bound or 100-word witness as of this checkpoint. All restrictions below apply only in their stated scope.

## Different anchor splits
In a fixed-zero prefix2/suffix5 normalization, 244 categories / 406 slots give a geometry-only sign CNF of 43,582 variables and 191,453 clauses. The local atlas has 16/4/25 minimal types at sizes 3/4/5 (all representatives directly checked; exhaustive classification is one enumeration). Its 25,640 threshold clauses were used for the same six 99-word seeds. All 1,305 one-addition options excluded across six DRAT-verified instances, and all six one-removal/two-addition category patterns excluded with checked DRAT. In the broader support-only model six add-one attempts were made: one exact refutation, five 20-second caps, not exclusions.

## Incremental support/sign separation
The anchor-pair normalization uses two known codewords and 98 additional slots. Use the unconditional geometry-only sign formula and separate sign-free local master, with the complete sizes 3–6 local atlas (292,535 restrictions). A sign-refuted support subset is lifted by isometries of the split coordinates and repeated category thresholds. Positive-only replay is required; failed assumptions involving missing words do not authorize a cut.
- First 34 master candidates: 165,312 lifted cuts.
- Monotone generalization: merging prefix symbol classes or deleting a whole binary suffix column cannot increase any pairwise distance. Thus an impossible coarsened pattern stays impossible; one further verified smaller core supplied 2,880 cuts.
- 30 subsequent incremental master candidates: 198,288 additional cuts, cumulative 366,480.
- 30 phase-guided candidates (soft phase preferences only, no hard seed restrictions): 141,768 additional cuts, cumulative 508,248. Each core directly checked by literal constraint search or independent DRAT replay, with record of both original and minimized core. Neither the unrestricted master nor the original problem has been refuted.

Same CaDiCaL 2.1.2 (official release rel-2.1.2), identical ten master clause sets: fresh solves 29.472 s vs persistent 4.738 s + 1.151 s startup = 5.889 s (5.0x overall); median 2.8473 vs 0.13278 s (21.4x). Identical ten sign problems: 3.432 s vs 0.330 s total (10.4x), medians 0.25087 and 0.009228 s (27x). Incremental additions included. No extrapolation to total time to solve. See logs and manifests.

Core minimization uses positive-only assumptions, bounded deletion queries and independent final refutation. Seeded exact three deletions/four additions remained open after bounded testing. Direct unrestricted sign+atlas solve also capped, not a proof.

## Boundary consistency
A selected pair's binary suffix sign difference, restricted to its shared support, completely classifies the pair under independent coordinate sign swaps. For each local triple or quadruple, enumerate possible boundary signatures and infer affine GF(2) equalities from masks. Combine these equations with provenance by Gaussian elimination. Triple-only tests and four-word tests are logged; the latter detected 5 of 42 known impossible cores, so this is not an adequate substitute for the full sign check. Pair-mask intersection alone was weak in sampled cases. Two-vertex separator composition is a separate promising exact method.

## Reproducibility
Scripts are published as developed; they use temporary data paths and the earlier unrestricted/two-center sources and artifacts in sibling archives. Regenerate the base sign/slot and master files using earlier scripts, local-atlas thresholds using the complete atlas sources, and cuts from the recorded representatives using local_core_library.expand. Raw bulky temporary CNFs/proofs and generated lifted-cut lists are not committed. The manifest records precisely which literal/minimized subset was refuted and the number of lifted clauses. For fresh reproduction use an independent DRAT checker for every UNSAT result; timeouts are not conclusions.
