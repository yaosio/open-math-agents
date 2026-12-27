# Singleton distance-graph certificates: 12 and 11 near-complement pairs

Scope: hypothetical even-parity 43-word binary code of length 21, distance >=10. A near-complement pair is at distance 20. Let t count these disjoint pairs, s=43-2t. Distances >=14 other than the pairs themselves are between singleton words. Let r count distance-18 edges; they form a matching and exclude other incident distance >=16 edges. Delete their endpoints and form the graph of distance-16 edges on m=s-2r vertices, p edges.

For a subset of k sign vectors, the squared sum norm is at most k²+20k-24e, where e counts its distance-16 edges (distance-10 base dot product 1, distance-16 dot product -11). For odd k the norm is >=21. Triangle-free, no 5-cycles. A 4-cycle is isolated and all external distances from its four vertices are <=12 because the four-vector sum vanishes. Maximum degree 4, and a degree-4 vertex cannot be adjacent to degree >=3 (weighted norm contradiction; see PAIR-GRAM-PROJECTION.md). This implies the average degree is <=3. Distance-16 neighbors of a vertex have pairwise distance exactly 10 because each is distance 5 from the center's complement and their distance is at least 10.

The relaxed singleton distance histograms are enumerated in source/near_pair_count_bound.py. The residual extra-distance budget is B=(21 floor(m²/4)-10 binom(m,2)-6p)/2. Each excess unit raises a pair distance by 2; only nonedges not sharing a neighbor can have any excess, each at most 2. Their Gram matrix is G=20I+J-12A-4X, with X symmetric and integer off-diagonal entries 0..2. Any PSD combination of vector inequalities, plus odd integer-vector norm >=21 where used, is a necessary constraint. LP/eigen routines propose vectors and nonnegative multipliers, but exact integer arithmetic checks each certificate. Branch certificates cover the entire integer box, not only sampled points.

## t=12 (fully excluded)
- r=0, m=19,p=28: residual graphs have one degree-2 vertex and 18 degree-3 vertices; isolated C4 cannot occur. 36 nonisomorphic girth>=6 graphs. Direct nauty generation agrees byte-for-byte with contraction/subdivision from 455 cubic 18-vertex candidates of girth>=5. Every graph has exact Gram dual contradiction even allowing all extra-distance budget B=6. Earlier direct branch proof also archived.
- r=1,m=17,p=25: two graphs (girth>=6, one degree-2 vertex). B=1. Exact negative-rank-two certificates exclude even one extra pair correction, see source/t12_gram_r1.py.
All 12..20 near-pair counts are therefore excluded. No claim for t<=11 or t=21.

## t=11 (six of eight residual cases excluded)
| r | m | p | status |
|---|---|---|---|
| 0 | 21 | 31 | all 800 graphs excluded (481 simple duals, 318 adaptive, final 21-box exact branch) |
| 0 | 21 | 30 | 32,395 candidate graphs, ongoing |
| 0 | 21 | 29 | open |
| 1 | 19 | 28 | earlier B=6 proof |
| 1 | 19 | 27 | all 1340 graphs excluded (333 simple, 964 adaptive parity, 42 deep parity, final 2-box column certificate) |
| 2 | 17 | 25 | earlier B=1 proof |
| 2 | 17 | 24 | all 73 graphs excluded (60 simple, 9 adaptive, 4 exact branch) |
| 3 | 15 | 21 | all 7 graphs excluded by exact duals |

Graph-generation source is source/geng_code_prune.c, nauty 2.9.3 (McKay and Piperno, doi:10.1016/j.jsc.2013.09.003, https://pallini.di.uniroma1.it/nauty2_9_3.tar.gz). The custom geng uses hereditary pruning. For m=21,p=30 use -D4 -t -f -p 21 30:30; an isolated C4 has degree deficit 4, impossible because 3m-2p=3. Exact certificates and small graph lists archived in experiments/certificates/singleton-certificates.tar.xz.part00 through part17. Concatenate these in lexical order into singleton-certificates.tar.xz, then extract from a parent directory in which the research checkout is named a21-binary-code (or copy the source files there). Then run python a21-binary-code/source/verify_gram_duals.py. No LP/eigensolver needed for replay.

## Column constraints
For center u and three distance-16 neighbors v1,v2,v3, the odd integer vector 2u+v1+v2+v3 has squared norm exactly 21 (at most 21 by dot products, at least 21 by coordinate parity). Thus each coordinate disagrees with u at least twice among the three neighbors. This forbids every monochromatic triple consisting of u and two of its neighbors. Degree four therefore has at most one neighbor matching u per coordinate. Normalize each column by complementing so bit 0 is 0. For each 7-cycle, the odd sum has squared norm exactly 21 as well. Every coordinate splits its vertices 3/4, and every nonedge on that cycle has distance exactly 10. These are necessary for every candidate; use them before trying to assemble a code. For the 32395 p30 graphs, the initial 2^20 possible normalized patterns per graph compress to 5,902,320 total after the degree constraints and 5,096,955 further with C7 balance, at most 304 per graph. No global result for p30 yet.
23000e9ddd43ee0a3270c0196ed35ab43bed2810049f333c440c3f1d48ec2ae2  /tmp/a21-singleton-certificates.tar.xz

## p30 completed
All 32,395 graph types excluded. Independently replayed the entire possible coordinate-pattern enumeration with different propagation (vertex neighbor counts instead of triple clauses; C7 check at terminal leaves). Exactly 5,096,955 patterns verified in 7.182 s, or 157.3 patterns/graph on average, compared to 2^20 normalized raw columns per graph. Each coordinate cut has deficit <=6 from floor(21²/4): p=30 implies p14>=6 (q=5 excluded by K2 parity), so singleton total excess >=102 and aggregate cut deficit <=6. Every nonedge sharing a neighbor has distance 10. Other nonedges allowed 10..14. Nonnegative real multiplicities of the possible columns must sum to 21. A primal minimum-violation LP proposes a nonnegative integer vector y over distance upper/lower constraints; exact contradiction is 21 min_w y^T A_w > y^T b. All except graph18 have such a certificate, verified without optimizer in source/verify_column_lps.py. Graph18 has 124 allowed patterns and its integer box splits give five exact contradictions (source/verify_column_integer.py). This closes p30; seven of eight t11 graph cases now closed. p29 remains, as do t<=10 and t21. No global upper bound.

Reproduce: concatenate experiments/certificates/p30-certificates.tar.xz.part00 through part18 and extract in a parent directory containing a21-binary-code. Build source/column_patterns_cycles.cpp and source/verify_column_patterns.cpp with C++17; run both with graph file experiments/t11-d16-g21e30.g6, cap6 (generator invocation arguments: graph, -1, output, 6; independent verifier: graph, output, 6). Run python a21-binary-code/source/verify_column_lps.py GRAPH PATTERNS a21-binary-code/experiments, then python a21-binary-code/source/verify_column_integer.py GRAPH 18 PATTERNS a21-binary-code/experiments/column-int-certs-t11-d16-g21e30-18.json. The NumPy integer replay explicitly bounds coefficient sums to avoid int64 overflow.
aa2c06fc5c3d3908c0af3bff05e1497cf1edc9123d125c91b681504c4bfd9f98  /tmp/a21-p30-certificates.tar.xz
