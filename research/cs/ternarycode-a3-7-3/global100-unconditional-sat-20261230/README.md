# Direct unconditional 100-word code model, exact global improvements

No SAT witness or proof of nonexistence, and no new overall numerical bound for A3(7,3). All structural results are unconditionally scoped to 100-word codes using published mixed and small-code classifications and independently reproduced Astra R≥6 proof; no reliance on Lyons' reported 105 bound.

## Global projected-cost moment cuts
R=B3−4830, and J3,J4 are aggregate binomial moments of triple cells. Exact small integer outlier histogram DP (t outside 3,4, cap8, at least two high cells) gives 11 aggregate R=6 signatures, convex hull with four vertices. Each facet extends to a valid affine inequality for ALL R>=6 via exact DP up to cost 99 and a monotone large-cost envelope:
  47(J3−J4)<=48 R+106825
  2 J3−J4<=3 R+5215
  3 J3−J4<=6 R+8155
  −15 J3+7 J4<=−5 R−39547
No enumeration of actual code sets. Independent helper audit passed.

Projection cost R_T is B_T−138 (nonnegative), r_i=sum costs through axis i, total R=sum_T R_T, total 3R=sum_i r_i. At least six axes and two distinct triple projections have positive cost from crossing. Thus R_T<=R−1; r_i+r_j>=1 for all distinct axes. Cell/axis/projection square bounds, exact conditional inequalities on membership of any pair, and fourth-order Johnson-space covariance valid; exact known99 census verification. For abstract total cost6, 3,838,380 multisets of six triples, 3,739,050 covering≥6 coordinates, 227 projection-intersection profiles, 9 verified convex hull facets. Each facet g·P<=H at R6 extends to g·P<=H+alpha(R²−36) for ALL integer R>=6, alpha=(49 max(g)-H)/13, because P_s>=0 and sum P_s=R². These are aggregate moment rules, not a new cardinality bound. Two/three marked-axis histogram models independently checked by direct known99 census; 386+270 cuts from numerical violated moments.

## Direct SAT with unconditional published caps
The direct model has one X per ternary word, exact distance constraints and hierarchical thresholds, all previously replayed global clean/dirty and owner necessities, published mixed cap74 and54, min26 max38. WLOG nominate exceptional coord6 and anchor D3 pair at root0 as 1110000 or 1100001. Cost squares and four exact hull inequalities transferred into CNF. First arithmetic build 1,427,623 vars/7,223,653 clauses with corrected anchor; optimized shared bit encoding halves to 713,073 vars/3,876,943 clauses (50.05% fewer variables, 46.33% fewer clauses). Both independently audited equivalent, all truncation bounds exact. Initial exploratory searches were interrupted after ~127s and ~322s with 8,705 and 58,642 conflicts respectively, not a strict same-node benchmark; no result. Optimized model's arithmetic bounds R_T≤204, R≤7140, r_i≤3060, J3≤23660,J4≤29435, sum cell cost²≤71400 justified from 100 words and cap8. No proof trace for exploratory runs.

Lightweight map generator exactly reproduces full var/clause counts (713073,3876943) by identical deterministic allocation with clauses counted rather than stored. Delta uses those exact indices and fresh variables. Published mixed shortening parent-child bounds, pair complement cap54, exact perfect 7/8 completion sibling bounds, and Astra nonempty36 constraints add 93,178 clauses; projection intersection products group shared R_T factors, 9 exact hull facets give total delta 47,772 vars/303,468 clauses.

## Stronger global WLOG high-fiber anchor
Astra guarantees a triple cell with at least5 words. Within a 5-subset of its 4-letter tails a D3 pair exists (d4-only max3 by coordinate injectivity). Choose this pair as normalized zero and D3 anchor while preserving nominated exceptional coord6. Three exhaustive geometries: T=(3,4,5), D3 anchor1110000; T=(3,4,6), same pair; T=(2,3,4), anchor1100001 (zero-based coordinate indices). For each, independently enumerate 27 possible other tails and 250 literal 5-cliques. Exact stabilizer (permutations preserving anchor pair and coord6, flips only equal free position) gives 23,23,64 reps. Selectors require one entire 5-subset, yielding complete WLOG disjunction of 110 normalized anchors. Independent orbit-removal audit confirmed every count and coverage. Delta 111 vars,552 clauses. This is not restricting to a particular assumed construction.

## Guided unrestricted search
Three verified 100-word near-codes have exactly one distance-two collision; normalize each to a different one of three high-fiber anchor geometries and initialize all word, occupancy and arithmetic phases. Phase hints are not constraints. C++ single incremental CaDiCaL retains learned clauses across phase rounds. Test actual 100 words independently if SAT; UNSAT needs exact proof replay.

Reproduction source scripts and exact logs here. Base:
 python global100_pub_cost_sat_optimized.py 100 base.cnf
 python global100_pub_cost_opt_map.py 100 map.json
 g++ -O3 -std=c++17 r6_abstract_projection_profiles.cpp -o /tmp/a373-r6-abstract-projection-profiles
 /tmp/a373-r6-abstract-projection-profiles >/tmp/a373-r6-abstract-projection-profiles.txt
 python global100_pub_cost_local_projection_delta.py map.json local.cnf
 python global100_high_fiber_anchor_delta.py local.cnf.meta high.cnf
Merge delta bodies with max nv and sum clause count. Phase scripts require raw near100 seeds (archived separately in preceding research, or omit phases to solve exact model normally); existing phase driver can read base plus merged delta.
