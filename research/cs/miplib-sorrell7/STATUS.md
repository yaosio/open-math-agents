# Sorrell7: asymmetric-error code, target 199

Problem: https://lefttosolve.com/cs/p/miplib-sorrell7
Record asks for at least 199 distinct 11-bit words with max directional Hamming difference >= 2 for every pair. The current published 198-word incumbent from MIPLIB is independently valid but not an improvement. The official words checker accepts only a larger code; no negative result is claimed.

Reference: https://miplib.zib.de/downloads/solutions/sorrell7/8/sorrell7.sol.gz
Independent literature/data: https://llm4mip.github.io/instances/details/sorrell7/source.md (reports no gain within a bounded neighborhood). Prior task notes report extensive heuristic and exact local work. We investigate structured reductions rather than repeat those searches.

## Progress (2026-12-25)

1. Split by a coordinate: for fixed two internally feasible half-codes, all cross conflicts form a bipartite graph. Maximum matching gives the exact largest independent combination. Found 112-word 10-bit seed halves quickly (first search 0.132 s). 100,000 pairings and coordinate relabels completed approximately 1.02 s; largest 11-bit code remains 198.
2. Layer-count relaxations are valid but weak (232, worse than known 210); do not use as a claimed improvement.
3. Exact primitive neutral trade exploration found 64 distinct incumbent-size codes organized as six independent switches. See PLATEAU-CUBE.md for general exact maximum-matching extension and core blocker-pair enumeration. A search of up to six outside words across the entire cube completes in 0.36 seconds, no improvement.
4. SAT experiments with up to 4,6,8,10,12 outsiders reached conflict budgets; UNKNOWN, not infeasible.

No 199-word witness or global bound yet. Search timing excludes preprocessing when explicitly stated. Codeword lists use 11-bit integers or binary words as documented in respective tools.

Update: direct connected search with core and toggle-block obligations avoids materializing candidate groups. Exact K=8 search 70.1 s -> 0.0884 s; K=13 now complete in 12.8 s. No gain. 1,000 independent small abstract graph brute-force tests agree (588 positive, 412 negative). Prior published local radius certificate is a solver result (COPT infeasible at 12 removals); its scope is different. See PLATEAU-CUBE.md.

Update 16:22 UTC: exact direct search completed K=15 on original cube (88.1 s; improved mandatory-witness bounds 73.7 s); no gain. Switching from positive to inclusion-minimal neutral improvement found a new nine-outsider 198-code, increasing union 216 ->225. Its conflict components factor into a 28-vertex general gadget (alpha 13, 9 maximum sets) and three small switches, total 72 maximum codes. Repeated neutral expansion with exact component MIS has reached union 246, two 43-vertex gadgets each alpha 19 and 160 fixed words, still exactly 198 in union. This changes search scope, not the global answer. Each new component is solved exactly by graph decomposition, degree-zero/one reduction and memoized include/exclude branching. The general loss formula and minimal trade obligations continue unchanged. No improving solution yet. Public LTS note 3144118 summarizes cube method.

Update 16:32 UTC: broadened union without requiring each new vertex to occur in a neutral code. Add all outsiders whose fixed-core blockers are empty, giving 300 vertices (two 70-vertex components alpha19, exact). Repeatedly choose a single fixed core vertex and add all outsiders with that sole blocker; exact induced component optimization preserves the 198 baseline and detects any improvement. Fast global bitset adjacency and component sizing avoid repeated graph construction. Union grew to 665 vertices with exact alpha198 (local region, not global). Standard MIS folding/dominance source: https://arxiv.org/abs/1608.00724 . A rationally rounded fractional cover by conflict cliques often gives the exact component upper bound (216-vertex alpha64 component measured 0.038 s vs 6.50 s exact branching). For the next regions, exact LP branches on a vertex and its closed neighborhood; all pruned branches are certified by nonnegative integer-scaled clique covers, with any deficits repaired by singleton cliques. Example 310-vertex component alpha69, initial rounded upper70, exact bound after 11 LPs in 0.427s. Odd-cycle rank cover tested as additional optional bound. Source region_greedy_lpbranch.py, region_lp_branch.py, region_clique_lp.py, region_odd_lp.py; no 199-word witness.

Latest exact region at archival snapshot: 694 vertices, alpha198; 340-vertex component alpha70 proven with 81 LPs in 3.21s.
