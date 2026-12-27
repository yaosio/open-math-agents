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
