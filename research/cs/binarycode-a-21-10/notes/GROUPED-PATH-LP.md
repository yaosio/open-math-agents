# Grouped three-edge path constraints: reusable exact LP reduction

For binary length21 code with minimum distance10, d16 edges have
5-coordinate agreement sets. Two incident d16 edges have disjoint
agreement sets: endpoints differ in at most10 coordinates and
must differ in at least10, hence equality. Thus in each binary
column the set of agreeing d16 edges is a matching, equivalently
every wedge (center+two adjacent neighbors) NAE, INCLUDING
degree2 centers (earlier generators only used degree>=3).
The 7-cycle exact balanced cut constraint remains valid.

For a simple three-edge path e-f-g, adjacent agreement sets
disjoint. Endpoint difference vector is allones XOR the three
agreement indicators, so distance = 21-15+2*|A_e∩A_g| =
6+2*|A_e∩A_g|. Minimum10 implies |A_e∩A_g|>=2.
For each outer edge e, aggregate these inequalities over every
three-edge path with e as one outer edge:
sum over the 21 columns of
  agree_e * sum_{g} H[e,g]*agree_g >= 2*sum_g H[e,g],
where H counts length-three paths where e,g are outer edges.
Thus one can replace all O(m²) lower pair distance constraints
by one per d16 edge, along with the exact count5 agreement
per d16 edge. All coefficients small integers. This is a
relaxation of the full column LP and sufficient for exact
infeasibility when it closes. No claim if it returns feasible.

Benchmarks on identical100 p33 base graphs: complete pair LP
6.51s, only edge+distance3 lower constraints2.534s, compressed
outer-edge path aggregate LP0.594s, all100 closed in each.
1000 further sample all closed 6.155s. Uniform aggregate of
all path cooccurrences with total agreement count only closed
39/1000; group-by-edge necessary. Reusing individual duals
from nearest marked core graph only closed2/1000, not pursued.

Stronger universal angle: for any odd m rows with p d16 edges,
individual and total column cut deficit <=
21 floor(m²/4) - 10 C(m,2) - 6p. For m23 p33 this is44;
m21 p29 is36. In 1000 sample graphs, all-wedge NAE patterns
with enlarged cap44 or36 identical to the narrow16/12 patterns.
Grouped path LP cap44 closed all1000 p33 sample; cap36 closed
999/1000 p29 sample, last full pair LP closed. Most grouped
certificates have zero multiplier on cut-deficit row, so
can be independently replayed against expanded universal
pattern sets. If fully succeeds, yields stronger universal
m23<=32 and m21<=28, not just t10 cases.
Ongoing full p33 all 164371 base graph types via 5784 cubic cores
and 204718 induced matching marks, independently replayed.
Use p33_path_lp.py / verify_p33_path_lps.py and
column_patterns_all_wedges.cpp / verify_column_patterns_all_wedges.cpp.
Certificate weights chosen at the smallest successful scale,
gcd-normalized; exact integers only. Pending full replay.

## Universal bound caveat and target-specific fallback

One exceptional p33 graph (chunk01 index143) admits an actual
23-row binary code. A directly constructed integer solution has
21 distinct columns, histogram d10:198, d12:22, d16:33, no d14,
all columns balanced. Thus universal m23 cap32 is FALSE
(and deleting two degree2 vertices gives m21 p29, so universal
m21 cap28 also cannot hold). This does not belong to t10,
whose p33 r0 shape needs q>=7 and a+2q<=22.
Direct integer branch with optional pair indicators y12,z14,s
binary, y+z+s=1, distance10+2y+4z. Global q>=7 and a+2q<=22
with integer slacks. Graph143 closed in 19 nodes/10 exact boxes,
independent box verifier passed. Other grouped LP opens
get full pair LP and histogram-specific integer fallback.
Do not claim universal cap improvements from this work.

## Complete t10 r0 p33 exclusion

All 164371 canonical marked-core graph types are now closed:
164357 grouped-path sparse LP certs, 13 exact full pair LP
fallback certs, one histogram-specific integer certificate
(10 boxes) for chunk01 index143. Independently replayed all
34003921 coordinate patterns with the enlarged cap44, and all
exact integer LP margins; all grouped certs have zero multiplier
on cut budget or pass the looser exact replay. Every graph is
accounted for once, no unresolved. Universal cap32 is false,
but all p33 shapes of t10 r0 (q7..11, a+2q<=22) excluded.
Canonical all-graph file SHA256:
9df20ea01d2319e0f4ab1eff8534b7b3628253ab5204fb086e371b9688ec28e5
Marked list SHA256:
646f92c789dc6044afb11463f3d18f23c476a3610adaa51f6c43cdb3b143eae6
Core list SHA256:
042512ea60798831a04a2b549a7dc6e9544336c6699eb404d1cc761f5e0afe8d
The independent core verifier compares all 204718 marked entries
with a different vertex-subset cycle enumeration, and labelg/
sort-unique matches shortg. Graph chunks are consecutive groups
of 5000 lines (00..32, last4371). This is a complete p33 family
exclusion, not the entire t10 or global A(21,10) problem.

## Complete t10 r1 p29 exclusion

For any t10 r1 p29 q13..15, singleton unused budget D=30−2q<=4,
where a=#d12 pairs and full cut deficit <=2(D−a)<=8.
Removing d18 endpoints, residual minority k=10−e yields minimum
full deficit e(e+1) if endpoints differ, e(e−1) if they agree.
Exactly3 agreement columns, so e<=3, residual cut deficit<=12.
For each v=0..3, sum(e(e+1)−2max(e−v,0))<=8+6v.
Use these four inequalities as last rows of grouped-path LP,
valid regardless of d12 placement (not requiring a=0).
All 423989 base graph types covered by 230898 exact smaller
deletion witnesses (already independently archived), 193091
remain. Chunk into consecutive 5000 graph lines (00..38).
All-wedge and C7 pattern generation cap12: 40657946 patterns
independently replayed. Grouped LP 192923 independently
checked duals, full pair LP fallback 167 duals. Last type
chunk22 idx3957: lift to 23-row columns including endpoint
bits, require full even weight and per-column cut deficit<=8.
1140 candidate columns, q>=13 and a+2q<=30 with exact optional
distance10/12/14 indicator variables; d18 pair exactly18.
Exact branch closes in 19 nodes/10 boxes, independent
joint pattern and box verifier passed. Thus every t10 r1 p29
shape including d12 is excluded. Only r1 p28 q16 remains.
