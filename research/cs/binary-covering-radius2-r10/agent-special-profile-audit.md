# Independent quotient occupancy audit

PASS: all pruning in quotient_support_orbits.py, quotient_profiles_general.py, profile_dfs.cpp is safe. No full expensive duplicate enumeration. Ordinary math/code audit, not Lean.

## Affine support classes and stabilizer

Translations by unit vectors generate translations. The listed elementary shears add one coordinate to another, are invertible self-inverse maps, and generate GL(4,2): row additions implement Gaussian elimination and row swaps are three additions. Consequently BFS via these 16 generators partitions all k-subsets into exact AGL(4,2) orbits. A support has full affine rank iff some orbit representative contains the fixed five-point affine basis. Choosing lexicographically least such representative is exhaustive. The separate basis-normalization algorithm enumerates every ordered affine basis in S, constructs inverse basis coordinate map, and likewise gets all normalized supports; order of the span list corresponds to binary coordinate vector by construction.

Each affine stabilizer map must send the inverse image of the fixed basis (contained in S) to that basis, hence the stab(S) normalization loop finds every stabilizer element. Export reindexes permutations by conjugating with the position order, preserving group action. Independently generated all 20,160 invertible linear maps by column choices and tested translations using image of first S point; every exported stabilizer at sizes 7..11 exactly equals the independent affine stabilizer.

Independent direct rank-of-mask counts at k7..11 are 11200,12840,11440,8008,4368. Full affine group order=322560; summing each set's exact orbit size 322560/|stab| also reproduces these totals, consistent with BFS. BFS itself guarantees nonduplication.

## Capacity requirements and safe pruning

Vertical target contains 63 nonzero points, requiring Σ_i binom(n_i,2)≥63. Every nonzero quotient difference d must have ≥64 cross pairs, Σ_{i<j:S_i+S_j=d} n_i n_j≥64. For each fixed d index pairs form a **matching** because unique counterpart x+d; this fact is essential for the convex bound. If d has a unique pair its product ≥64, so AM-GM gives sum≥16, and any endpoint already assigned implies ceil(64/assigned endpoint) lower bound. Taking maximum across assigned neighbors for each unassigned vertex is safe. Selecting any vertex-disjoint subset of unique edges and requiring their summed individual lower-bound deficits is safe: deficits consume disjoint slack vertices; not optimizing this matching only weakens bound.

After fixing baseline lower bounds lb and available slack r, the maximum product contribution of a pair with both endpoints unassigned and slack q is attained at integer balance subject to initial lower bounds: x=max(a,min(floor((a+b+q)/2),a+q)); value x(a+b+q−x). This is discrete convex in q≥0: while the smaller lower-bound side catches up, slopes are constant equal to larger side, and after balance slopes increase by zero or one each step (floor((a+b+q)^2/4)). A pair with one endpoint assigned has linear gain; an assigned pair has zero. Thus each pair's gain function g_i(q) is convex, g_i(0)=0, so g_i(q)≤(q/r)g_i(r) for 0≤q≤r. Since d-pairs form a matching, slack allocated to their endpoints sums≤r. Therefore total gain≤max_i g_i(r). The code's base+maxbonus is a valid upper bound even though different shifts may require inconsistent allocations, and exact for that single shift absent other requirements.

Vertical gain similarly Σ_i [lb_i q_i+binom(q_i,2)]≤max unassigned lb_i*r+binom(r,2), attained by concentrating all slack in a largest unassigned fiber. No slack is assigned to fixed vertices. At final DFS depth r must be zero for a leaf to output; capacity checks immediately before leaf enforce all inequalities. Positive-integer recursion bounds and reset logic are sound. Explicit capped flag in C++, and node-count cap in Python, must be respected; recorded 7..11 runs show uncapped.

Partial lex-leader: compare candidate tuple to tuple with entries permuted by any support stabilizer. When first comparison is unknown because p[i]>k, stop comparing that permutation. If first known strict comparison is greater, all completions remain lex greater; else if less no constraint from that permutation. This prunes only noncanonical completions. At complete tuple all comparisons determined; lex least representative survives, including ties/fixed points. Conjugating export order ensures canonicality relative to actual DFS position order, not original sorted support. No skipped orbit.

## Independent controls

Run agent-special-profile-audit.py. Every exported profile at sizes7..11 was independently checked for positive counts, sum50, all vertical/cross capacities, distinctness, and actual affine stabilizer lex minimality. Counts by exact support case:

- k7: missing difference / 2
- k8: missing difference / missing difference / 2
- k9: 4 / 21 / 0
- k10: 218 / 43 / 56
- k11: 1245 / 695

Additionally 226 small residual completion sets, sampled from archived feasible prefixes plus random positive prefixes, were enumerated by explicit four-variable compositions (no shared capacity pruning or partial lex prune). For each selected prefix, direct complete capacity and lex checks reproduced exactly the archived result subset. See agent-special-profile-audit.log.

These controls verify output and local enumeration, not a separately exhaustive all-prefix rerun. Completeness of uncapped global runs follows from the mathematical pruning audit. All profiles satisfy only **necessary numerical capacity** constraints, not actual difference-basis existence.
