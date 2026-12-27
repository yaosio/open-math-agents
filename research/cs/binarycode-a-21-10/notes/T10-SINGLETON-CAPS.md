# Universal smaller singleton graph bounds and the ten-pair family

For any odd m sign rows of length21, pair distance>=10 and even, with no d18/d20 (residual singleton subgraph), let p count d16 edges. Such graph triangle-free, no5-cycle, C4 isolated, degree4 star isolated (proof in P29-QUADRATIC-CERTIFICATE.md, prior local lemma credited). Average degree<=3. Odd sum norm gives p<=floor((m²+20m-21)/24). If degree deficit 3m-2p<7, isolated degree4 star (deficit7) impossible. An isolated C4 consumes four vertices/edges; in each below case residual density contradicts earlier universal cap (or odd norm). Thus maxdegree3, girth>=6.

Universal exclusions (not assuming global 43-code histogram):
- m13 p17: nauty5 graphs, max extra e budget0; NAE/C7 pattern enumeration230, independent pattern check; all5 exact column LP duals, independently replayed.
- m15 p20: nauty66 graphs, extra e budget3; 5193 patterns independently checked (cap6 per-column), all66 exact LP duals independently replayed.
- m17 p23: nauty1008 graphs, extra e budget7; 120166 patterns independently checked (cap14). All but graph904 exact LP duals, final 146 patterns integer branch3 nodes,2 boxes and independent exact replay.
- Previous m15 p21, m17 p24/25, m19 p27/28, m21 p31 already proved by universal Gram budget certificates.
- Previous m21 p30 used cap6 from t11 histogram, but independent pattern replay with all budget-permitted cap30 yielded exactly same 5,096,955 patterns on all32395 graphs. Therefore its exact dual and integer certificate extend to every m21 p30 graph without that histogram. (Log verify-column-patterns-g21e30-cap30.log.)

Thus universal max p for m13,15,17,19,21 is <=16,19,22,25,29 respectively. For m23 p34 (deficit1), degree4 star impossible and exactly one degree2 rest3; deleting that vertex and a neighbor loses4 edges, leaving m21 p30, impossible. Hence p<=33 at m23.

For t10 near-complement pairs in a 43-word code, singleton s23, r distance18 edges matching, p residual distance16 edges, q distance14 edges. Enumerate R=12r+6p+2q, necessary R>=210 plus singleton budget 4r+3p+2q<=121, K2/K3 parity rules in source/near_pair_count_bound.py. Earlier 508 full histogram possibilities now 106 after the universal caps: all r>=3 eliminated outright, r0 p31,32,33; r1 p28,29; r2 p25 remains. Source/t10_near_pair_caps.py; no complete t10 exclusion yet. m19 p26 exact test completed and independently replayed. See below. Exploratory m13 p16 has integer-compatible column representations, so cannot universally improve cap16 via current constraints. m15 p19 partly feasible relaxation, no claim.

With m19 p26 excluded (cap25): m21 p29 graph must have min degree2 (leaf+neighbor deletion loses<=3) and five independent degree2 vertices (adjacent two lose3). No degree3 with three degree2 neighbors (delete4 loses6 -> m17 p23). No adjacent degree3 both with two degree2 neighbors (delete6 loses9 -> m15 p20). For any connected subset S with k6 or8 vertices and l degree2, deletion loses3k-l-e(S). If k6 and e+l>=9 or k8 and e+l>=12, residual m15 p20 or m13 p17 impossible. source/p29_universal_prune.cpp is conditional filter, not yet a universal p29 certificate.


## m19 p26 exact universal exclusion (restored and replayed after computer restart)

All 19,644 subcubic graphs of girth at least6, 3,688,685 allowed patterns (unrestricted per-column deficit cap30), 19,643 exact LP separating vectors, final graph3728 176 patterns and two integer boxes. Independent pattern and integer/LP replays passed. Thus m19 p<=25. Graph generator: nauty2.9.3 geng -D3 -t -f -p 19 26:26. Certificate archive and replay scripts recorded in experiments/certificates. This does not close the t10 case.
