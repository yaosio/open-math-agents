# select-8th-of-16 — status, 2026-12-24 06:28 UTC

## Proved, unconditionally
- Literature: 28 ≤ V₈(16) ≤ 29 (SEA2025 lower; Cremer 2026 upper). Independently reproduced 29-comparison tree, not a new bound.
- Arbitrary selection-order projection: for lower ideal D, upper ideal U, retained S and adjusted rank k−|D|, V_k(P) ≥ V_{k−|D|}(P[S])+|X|+|Y|. X/Y are deleted keys lacking known successor/predecessor outside the opposite block. Lean: ProjectionExtension.lean; weighted charges and tight-cut move exclusions: WeightedProjection.lean, AdditionalProjection.lean.
- Weighted second selection: r minimal roots, d_v sole-predecessor dependents, c_v surcharge; exact cost r+ceil(log₂ Σ_v 2^(d_v+c_v))−2. Lean: WeightedRankTwoUpper.lean, WeightedRankTwoPoset.lean.
- Exact candidate reduction, dual rank, relabeling, strengthened orders, exhaustive comparison refutation, twin orbits, ideal branching, locked gateways: RankReduction.lean, RankDual.lean, SymmetricOpening.lean, RefutationStep.lean, TwinOrbits.lean, IdealBranch.lean, LockedGeneral.lean. Kernel checked with standard axioms; reduction/duality are established SEA2025 results.

## Proved conditionally
- All wholly outcome-symmetric 9-comparison openings within a 28-comparison algorithm are impossible. Independently checked 52-state symmetric prefix DAG and every frontier at depths15,14,13,12,11,10,9 using published/corpus lower bounds and checked contractual indices; depth10 six exact root correspondences verified, with 38 direct child refutations and 10 nested child refutations. Depth9 all five roots independently checked, using 27 full child classes and stronger shared contracts. Therefore some path must turn asymmetric by step9. Not a full proof of 29.
- R16 runner-up opening impossible within28 via 14-key projection, conditional Lean RunnerupShort.lean on V₆(14)≥24. Optimal 15-key median can begin with seven disjoint pairs (81-node independently checked proof, conditional reference bounds).
- Incremental proof checkpoint round50: 436,042 extra raw lower records, 18,442 upper records; additionally baseline47,933 upper and12,938 forward lower. No circular imports; reproduction steps in REPRODUCE.md.

## Ruled out
- Leaf counting alone cannot prove29: published 29-tree has fewer than 2²⁸ unfolded leaves. Single-spine constructive search exhausted; arbitrary full root still UNKNOWN.
- Same tight-cut test: 80,155→26,744 states; 16.78→7.20 s. Adaptive ideal enumeration on identical100k states: 35.03→7.41 s (79% reduction). Independent checker 31.24→9.12 s on identical proof. Exact child-split preparation: 29.65→4.50 s with C++ (85%), same 87 selected outcome mappings. Twin-orbit/edge compaction and extra upper strengthening yielded little runtime improvement. Broad smaller 13/14-key cut targets all78 YES; selective 15-key targets far more useful (32/36 NO in one batch).

## Current bottleneck
Prove all remaining asymmetric alternatives impossible or construct a 28-tree. Depth10 frontier completed by repeatedly splitting exact hard first comparisons and importing independent proof facts. Targeted 15-key cuts reduced four stubborn child masks 61→30, 15→9, 27→12, 21→21; three then refuted with smaller direct searches, last via ten nested exact choices. Depth9 frontier now complete; depth8 states20,21 independently refuted, remaining17–19. In particular eight disjoint pairs cannot begin a 28-comparison algorithm (two-node conditional certificate). Continue structured work, not arbitrary cutoff increases. Root statement PR #347952 pending; normal note lease refused409, staged LTS-NOTE.md. Public wiki search works, API blocked. Cloud ~10GB RAM, 20GB disk; no full search resource bound. GitHub retains proofs and checks. Exact problem remains open.
