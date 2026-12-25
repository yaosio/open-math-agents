# Quaternary code task handoff (Dec 25, 15:51 UTC)
Result: no strict improvement in any of the five checker-accepted cells.
Do not submit any answer or claim a global upper bound. Repeated
independent construction methods hit the same records or capped.
The work did produce reusable mathematically sound pruning and
construction techniques, with reproducible source/ordinary proofs.

## Best established local results
- Reconstructed size164 length6 distance3 from C5 orbits in .14s,
  exact checker confirms equal (not improvement); no gain up to12
  removals, uniform orbit repairs up to20/40 actual words in order2/4
  subgroup families. All outside words block >=5.
- Size352 length8 distance4 known baseline: no gain up to12 deletions
  (8070 representative groups in5.85s). K13 generic Hall/hist only
  prefilter, reduces 63,600 candidate words to33,744; not refuted.
- Size128 and512: no gain up to12 deletions on known baselines.
- Size76 length8 distance5: no gain up to12 deletions; no neutral
  move up to11 deletions. K11 all 61,985 candidates deleted by exact
  necessary fixed-point pruning; final no groups. K12 all but
  1,572 of64,569 removed, final exact 59,737 support groups/6.20s.
  K13 capped/UNKNOWN; no gain found, not exact.
- Complete fixed-two-column recoloring no augmentation for 164,
  352,76; all 10,752 additive512 projected cases via degree lemma.
  Larger projection modifications only tested structured families,
  no gain. Recombination/near-code/affine/multipartite/contracted
  alphabet searches did not improve any record; bounded trials
  recorded distinctly from exact negatives.

## Reusable methods
1. Projection resource ownership: exact code conflict iff shared
   projection on n-d+1 coordinates.
2. Minimal-gain blocker incidence connected; strict dual Hall.
   Generic watched Hall matching/arc consistency, isometry quotient.
3. Compatible-pair support union branching, capacity triple index,
   exact small-tail missing blocker histogram, fractional and
   cardinality histogram upper bounds. Cascading removes candidates
   without enumerating deletion subsets. Generic tested incumbent
   sizes up to512 (fixed mask implementation), theory arbitrary.
4. Two-parent exact max independent union via bipartite matching,
   all neutral mixtures via implication closure and vertex deletion.
5. Punctured projection graph maximum degree <=(q-1)^2 for d>=3
   and d-1 removed coordinates. General combinatorial proof, no
   novelty claim. Exact hyperplane obstruction and algebraic affine
   component character-separation formulation.
See CONNECTED-REPAIR.md, MATCHING-CROSSOVER.md, ORBIT-CAVITY.md,
PROJECTION-RECOLOR.md, CAPACITY-FILTERS.md, CONSTRUCTIVE-ALTERNATIVES.md.
Source, controls, logs, baseline data attribution preserved. Original
paper references in PRELIMINARY.md. No private lease token in repo.
LTS consolidated note #3141281 was verified; final useful note
should link repo and mention only new theorem/major pruning result,
not duplicate every benchmark. Wiki API unavailable, do not bypass.
Owner requested useful generalized notes only.
