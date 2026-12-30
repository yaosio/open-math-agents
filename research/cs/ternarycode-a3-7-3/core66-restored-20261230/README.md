# Corrected order-12 core >=66 exclusion restored (2026-12-30 00:33 UTC)

The earlier raw unary-counter encoding error was real, and the old SAT
certificates remain invalid for the intended formula. This checkpoint
restores the 66 threshold via entirely corrected evidence:
- Correct canonical outer enumeration of all full invariant cores >=66,
  18,878 cores, 51 difficult pools. 33 independently checked exact LP
  dual exclusions remain valid; 18 residual pools map to 8 literal
  Hamming-isometry classes.
- Cases 0..6 solved with corrected exact unary threshold counts, shared
  exact orbit capacities, genuine disjoint-clique occupancy counts,
  lex-leader symmetry and exact triple constraints. Each corrected SAT
  instance is UNSAT and each fresh DRAT proof independently VERIFIED.
  Positive 99-word control checked on corrected/reuse encoding.
- Case 7 capped in corrected SAT, but an independent simpler exact
  clique proof resolves it: all 201 compatible words end in digit0,
  partition by second least significant trit into 3 67-word slices.
  Max compatible clique in each is exactly11 (checked by independent
  direct literal greedy-colored clique enumeration, 6963 total nodes).
  Therefore total residual maximum<=33, strictly below 34 needed
  beyond the fixed 66-word core. Reconstructed full pool literally
  from all2187 words compatible to fixed core, matching input exactly.
- No ≥66 invariant intact core possible in a size100 code under this
  order12 group, or any conjugate of it. Thus full-core bound<=63 is
  now safe for arbitrary size100 search, but no smaller bound yet.
- Earlier >=60 claim REMAINS RETRACTED. Do not use corecap57. The
  correct core60/63 remainder catalog has 210 classes; a new exact
  fractional LP (reusing global orbit capacity atlas) rejects 140.
  Remaining70 are being checked with direct slice/nested slice bounds
  and corrected SAT. For case200, all three slices cap14, needing40
  forces one slice of14 words. All384 such anchors checked, conditional
  residual upper bounds exclude the case. Cases208/210 also independently
  excluded by nested/bare slice bounds. Case207 core63 need37, single
  coordinate cap39 alone doesn't exclude; corrected SAT and nested bound
  separately do. Nothing claimed on remaining caps.
- Independent helper audited all exact_groups call sites: only original
  hardpool raw word list misuse found; global master groups genuinely
  unary thresholds. New corrected CNF and canonical/slice proofs audited.
- Mixed distance histogram benchmark: low range before vs axis vs joint
  all have 4,097,152 integer histograms when existing Fourier gap is
  included. Thus new interval/joint cuts not additional eliminations
  in this histogram-only relaxation; can improve propagation, not a
  proven global search-space count reduction. Orbit-cap rules independent.

Reproduce with recorded exact inputs from previous checkpoints and
order12_hardpool_sat_correct.py; CaDiCaL + drat-trim for 0..6; run
order12_slice_pool_caps.py 7. Complete source and checksums archived.
