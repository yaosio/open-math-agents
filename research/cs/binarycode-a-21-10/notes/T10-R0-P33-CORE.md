# t10 r0 p33 core reduction (ongoing, not full exclusion)

For 23 singleton rows and 33 d16 edges, deficit 3m−2p=3 excludes
a degree4 isolated star (deficit7). Isolated C4 would leave 19 vertices
and29 d16 edges, exceeding the universal cap25. Hence subcubic girth>=6.
No degree0/1 vertex: deleting it and a suitable neighbor loses<=3,
leaving 21 vertices with >=30 edges, contradiction cap29. Exactly
three degree2 vertices, independent by the same deletion bound.
If two degree2 vertices lie at distance<=3, extend their connecting
path to any four vertices; a connected four-set containing at least
two low vertices has e+l>=5, so deletion loses<=7, leaving 19
vertices with>=26 edges, contradiction cap25.
Therefore the three degree2 vertices have pairwise distance>=4.
Suppress them to get a simple cubic core on20 vertices and mark
three edges. No loops or parallel edges: the resulting original
cycles would have length less than6. The marked edges form an
induced matching (endpoints of distinct marked edges neither equal
nor adjacent). Core triangles and quadrilaterals are impossible:
an induced matching cannot subdivide sufficiently many edges to
make any such cycle length>=6. Each 5-cycle must contain a mark.

Nauty2.9.3 geng -d3 -D3 -t -f 20 30:30 gives 5784 core types.
14,691,360 matching triples, 597,174 hit all 5-cycles, only
204,718 are induced matchings. Steiner condition excluding
connected six-sets with all3 low vertices gives no extra
cuts once induced matching applied (all 204718 pass).
This structural reduction applies to ALL p33 shapes.

For the saturated q11 shape only: full 23 singleton columns
all balanced11/12, orient weight12, every row even, q=row d16
degree parity. Ambient even space dim20 Arf1; coefficient space
first22 rows (sum all23=0). K=J+I+A+d1^T+1d^T, rank<=20.
Rank20 requires Arf1 and qrad0, radical entirely kernel; exact
even-subset pair norm parity and short odd edge relation tests.
Rank16/18 retained without kernel search.
204718 ->19688 rank-only ->19138 relation pass marked graphs,
then nauty shortg -q gives 14532 distinct isomorphism types.
Connected deletion subset k=4/6/8/10 with l low-degree vertices
and e induced edges violates universal smaller cap if l+e>=
5/8/11/14 respectively. 70 ten-vertex witnesses, 14462 remain.
These 14462 are undergoing exact LP on saturated balanced
column patterns. No claim full exclusion until independent
coverage, exact dual/box replay, and archive complete.

## Reusable extension to unsaturated no-d12 branches

For any 23 singleton rows, orient every column to even weight
c_j=12+2u_j, u_j integer. The cut deficit from 132 is
2u_j(2u_j+1). Let D=121−4r−3p−2q. If a is the number of d12
singleton pairs, then D=a+sum_j u_j(2u_j+1). Thus sum u_j
has parity D−a. Row sign Gram sum yields
w_i=32−2E_i+2 sum u_j−4 sum u_j b_ij,
where E_i is total pair excess incident to that row. Consequently
q(row_i)=wt(row_i)/2 mod2=degree_(d12+d16)(i)+D−a mod2.
In p33 r0, D=22−2q is even. If a=0, q(row_i)=d16 degree
parity for **all** q7..11, not just the saturated q11.
The already proved graph-level quadratic restrictions apply
unchanged. The remaining cut deficit across 21 columns is
2D<=16. A single exact LP/column search with cap16 and total
deficit<=16 can potentially exclude all five no-d12 shapes at
once. Integer branch must enforce optional distances10 or14.
The a>0 cases require the changed parity adjacency graph and
are not covered.

## Complete p33 no-d12 exclusion, all q7..11

Independent graph-level replay uses vertex-subset C5 enumeration,
edge compatibility for induced matching, explicit congruence in
even-subset basis; identical 19138 marked graphs. Independent
canonical labeling plus sort-unique reproduces 14532 unique
graphs. All 70 deletion witnesses directly checked; 14462 remain.

Saturated cap0 patterns 3324938 independently replayed. Exact LP
certificates 14461, one graph427 closed by 2 integer boxes.
Expanded cap16 patterns 3764508 independently replayed. With total
deficit<=16, all q7..11 no-d12 shapes covered by the same graph
filter. Rather than rerun all LPs, use the balanced exact sparse
vector y, evaluate score y*A for every expanded column, add
lambda times its cut deficit delta (lambda nonnegative integer).
The exact separation is
21*min_col(score+lambda*delta)-y*b-16*lambda>0.
For each possible delta retain the minimum score. Maximize over
integer lambda at floor/ceil of pairwise line intersections and
zero; any positive gap is sufficient, independent of optimum.
On identical 1000-graph test, 962 certs reused in0.85s, remaining38
fresh in2.808s, versus80.407s full fresh, same 999 closed and graph427
open (about22x). On all14462, 14095 exact certs reused in7.793s,
367 fresh in25.784s, of which366 closed. All14461 sparse certificates
independently replayed, minimum gap7241. Graph427: 386 patterns,
integer equations for optional distance10/14, total deficit
<=16 via integer slack, 2 terminal boxes independently verified.

Thus p33 q7..11 and a=0 are all impossible. Remaining p33
cases have a>=1 distance12 pair, necessarily q<=10. Still not
a global proof. The exact broad certificate is archived; saturated
certificates can be regenerated from the included source.
