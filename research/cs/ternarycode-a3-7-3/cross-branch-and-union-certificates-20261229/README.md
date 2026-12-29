# Cross-verified search rules and multi-parent union certificates

Original A_3(7,3)>=100 remains open in our work. These are scoped necessary consequences and exact finite-family exclusions.

## Transfer learned constraints between branches

Translate the normalized full-word label variable IDs between high and low CNFs, leaving projected selection variables unchanged. Verify each cross candidate by reverse unit propagation against the opposite base plus its already checked RUP chain. High received14,581 new clauses, low21,320; independently checked via forward RUP-only derivation, not UNSAT refutation. After canonical renumbering there are47,422 high and47,429 low clauses, intersection47,419, union47,432. Only3 high-only and10 low-only. Scoped consequence checks of all13 not shared: two high-only implications verified independently in low by SAT/DRAT, remaining11 capped, not false. No global witness.

Meaningful distinction: among47,419 shared learned clauses, 47,414 are already locally implied by literal compatibility, one color label per tail and the fixed normalized root/triangle; they are propagation shortcuts, not newly excluded global configurations. Five source clauses have locally feasible violations, expanding to13 minimal nontrivial actual-word implications (including two forbidden compatible pairs), with all fixed-anchor conditions and branch context retained. No unconditional required word. The guided-anchor near-code pilot had zero implication violations in both baseline and guidance runs, so this bias did not help.

The newer low 30-minute cap trace provided13,695 further RUP-verified clauses, bringing its ordered combined chain to61,124. The older high15-minute cap trace supplied13,185 additional clauses beyond the cross chain, for60,607 high total. Both independently verified forward RUP-only derivations; no refutation. High currently running with32,841 earlier rules, low with61,124 combined rules. Raw obsolete capped proof traces removed from scratch to recover disk space, after preserving their SHA256 and sizes, all useful extracted patterns and checked derivations. These incomplete traces were not proofs.

## Independent multi-parent union exclusion

63 unions of several valid99 parents selected from the high-overlap alignment family: 55 excluded by integer-rounded fractional clique-cover duals (all independently replayed by verify_aligned_multi_union_lp.py); six by exact SAT/DRAT; final two (199 and204 candidate words) by elementary independent-set graph reductions. Generated complete binary search traces for those last two, then independently replayed every operation using Python integer adjacency bitsets. Both traces verify UNSAT at size100: 793,277 and533,598 nodes, SHA256 and timings recorded. Deterministic trace generation takes ~5s and can reproduce the bulky traces from the included word lists; trace verifier checks all branch/reduction preconditions and literal clique-cover certificates. Thus all63 scoped unions excluded.

Odd-cycle LP cuts tightened the two hard unions from108.0 to105.000135 and105.333345 to104.57979, insufficient to exclude on their own. General graph degree0/1, triangle, degree2 fold and dominance reductions work. In-place forced reductions with reverse witness reconstruction reduce graph copies (same 793277 nodes, ~4.7s→3.35s on one input); extra simplicial/false-twin rules reduced nodes slightly but ran slower, not claimed as speedup. 400 independently brute-verified decisions on random small ternary graphs agree.

Half-integral vertex-cover bound from bipartite double-graph maximum matching: minimum cover yields x_v in {0,1/2,1}, V0 can be included in a maximum independent set and V1 excluded (all neighbors of V0 are V1; Hall matching V1 into V0 follows from LP optimality, so any cover can be replaced on V0 union V1 by V1 without increasing size). Activating only when needed > n/2 greatly reduces bound-check overhead. 200 independent small brute checks passed. It excluded the merged218-word union in47.6s after earlier90s cap. Larger merged union family and restricted constructive heuristics underway.

## Circuit repairs

Audited parent circuit solver now excludes all11 aligned near arrangements through12-word cumulative repairs, with independent different C++ solver crosschecking through10 and earlier DRAT through7. This is not a global 100-code upper bound. For the one-blocker-short core, reuse a single scan for all extra blockers; cardinality of base + extra is a sound upper bound before clique solver. Candidate rows with at most one blocker outside the core must hit one of two reference blockers inside (or be singleton); indexing each by two rarest blockers reduces scan. Case0 r11 same exact branch/cavity counts, 18.79→13.32s. No pattern-specific optimization changes existence claims.

Data/verified chain files compressed; regenerate large trace certificates deterministically from source and included inputs. No 100-word witness.
