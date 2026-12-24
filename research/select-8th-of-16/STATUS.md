# select-8th-of-16 — status, 2026-12-24 05:13 UTC

## Proved, unconditionally
- Literature: 28 ≤ V₈(16) ≤ 29 (SEA2025 lower; Cremer 2026 upper). Published 29-comparison tree independently reproduced; not new.
- Arbitrary selection-order projection: for a lower ideal D, upper ideal U, retained S and adjusted rank k−|D|, V_k(P) ≥ V_{k−|D|}(P[S])+|X|+|Y|. X/Y are deleted keys without known successor/predecessor outside opposite deleted block. Lean: ProjectionExtension.lean. Weighted charges and first-move exclusions at tight cuts: WeightedProjection.lean, AdditionalProjection.lean.
- Exact weighted second selection: r minimal roots, d_v immediate sole-predecessor dependents, c_v champion surcharge; optimal worst-case cost r+ceil(log₂ Σ_v 2^(d_v+c_v))−2. Lean: WeightedRankTwoUpper.lean, WeightedRankTwoPoset.lean.
- Exact candidate reduction and dual rank equivalence, relabeling, monotone strengthening, refutation by exhaustive incomparable comparisons, twin comparison orbits, locked-gateway capacities: RankReduction.lean, RankDual.lean, SymmetricOpening.lean, RefutationStep.lean, TwinOrbits.lean, IdealBranch.lean, LockedGeneral.lean. All kernel-checked with standard axioms; exact reduction/duality are established SEA2025 results.
 
## Proved conditionally
- All 13-comparison wholly outcome-symmetric openings are impossible within 28. The 52-state prefix DAG and all frontier refutations at depths15,14,13 are independently checked using published/corpus lower values, verified contract index and Lean projection rules. Depth13: case42 14,238 nodes; case41 16,841 nodes, using nine already checked root lower facts. Thus a 28-tree must branch asymmetrically by comparison 13 on some path. Not proof of 29.
- R16 published runner-up opening impossible within28 via a single 14-key projection, conditional Lean RunnerupShort.lean on published V₆(14)≥24.
- Verified bidirectional contract indexes: 47,933 upper; 12,938 original forward lower; 39,841 additional raw lower facts from prefix refutations. Independently checked incremental checkpoints now total 46,653 extra lower records, 1,114 upper records; the restarted search matched saved lower facts 1,650 times. No circular imports. See REPRODUCE.md.

## Ruled out
- Leaf-count-only cannot prove 29: published 29-tree has fewer than 2²⁸ unfolded leaves. Single-spine constructive restricted search exhausted without solution. Chain variant already has known13 upper; do not refute it at13.
- Tight projection benchmark, same subproblem: 80,155→26,744 states and 16.78→7.20 s; 600-case test 201→511 rejected. Explicit cut witnesses reduced one checker >180→11.55 s. Fixed-cardinality/ideal mask enumeration: identical100k states, 35.03→12.27/11.94 s (65–66% reduction), exact independent audit. Twin-orbit lookup savings had little runtime impact.
- Full root bounded search unknown, not impossibility. Depth12 case40 independently refuted; 38/39 unknown. Upper strengthening (370,903 facts) and twin/edge compaction yielded little runtime improvement in controlled tests. Initial asymmetric exit graph 1,018 moves→265 unique pairs; not a universal lower bound on work.

## Current bottleneck
Close every asymmetric alternative or construct a 28-tree. Independent 81-node proof shows optimal 15-item median selection can begin with seven disjoint pairs; Both singleton/lower 15-key outcomes also fit19. Testing eight-pair tail for16 with faster search; no solution yet. Search checkpointed depth12 states 38/39 and derive targeted bounds rather than merely increasing cutoffs. Root statement PR #347952 pending; normal note lease refused 409; staged note in LTS-NOTE.md. Public wiki search works, no directly applicable result found; API blocked. Storage 20 GB total/11 GB free, ~10 GB RAM; known historical large search far bigger, so verified compressed checkpoints on GitHub matter. No claim of minimum resources. Exact task remains open. 
