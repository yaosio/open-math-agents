# Complete t10 r1 p28 q16 exclusion

The only remaining r1 shape after p29 closes has p28,q16.
Full singleton excess budget D=121−4−84−32=1, so at most
one d12 pair (a=0 or1) and total 23-row column cut deficit
<=2(D−a). Orient full columns even weight: if a=0 exactly
one unbalanced weight10 column, others12; if a=1 all12.

## Base graph and deletion constraints
The 21 residual rows (remove two d18 endpoints) have 28
d16 edges. Deficit7. Isolated degree4 star consumes deficit7,
leaving 16 cubic vertices with24 edges; delete one vertex
to get15 with21>cap19. Isolated C4 leaves17 with24>cap22.
Hence subcubic girth>=6. No isolate: remove it with another
vertex degree<=2, leaving19 with>=26 edges (other low vertex
exists by degree deficit). At most one leaf, since deleting
two leaves loses<=2; its neighbor cubic by the same pair
deletion cap. Thus degree deficit7 is either seven deg2 or
one leaf and five deg2. Generate nauty2.9.3
geng -d1 -D3 -t -f -p 21 28:28: 2489854 graph types.
Exact low-degree-rich deletion witnesses with k=2,4,6,8
remove 322436 (249884,49978,16966,5608); independent direct
remaining-edge count replay confirms 2167418 survivors.

## Three agreement-coordinate coloring (helper idea)
Let C be the 3 coordinates on which the d18 endpoints x,y
agree. For any residual row z, d(x,z)+d(y,z)=18+2*k_C,
where k_C is its disagreement weight on C. Endpoints cannot
have d16 to any other singleton (binary triple distance sum
<=42). Therefore an ordinary row has weight1 (both d10) or
3 (d10,d14); if sole d12 incident to an endpoint, one
exceptional row U has weight2 (d10,d12). Let T be weight3
rows, ordinary nonT weight1 has three possible colors.
At any d16 vertex the incident agreement sets disjoint, so
their C agreement masks pairwise disjoint. Two T vertices
cannot share neighbor (both agree with it on its nonzero C
bits); adjacent T agree on all C bits and cannot have another
neighbor, and there aren't two leaves. Therefore T pairwise
distance>=3 and closed neighborhoods disjoint. Every cubic
ordinary weight1 row must have T neighbor unless adjacent U:
three ordinary neighbors can only use two zero-agreement
coordinates of center. A cubic T cannot be adjacent U because
U consumes two of three agreement coordinates. A pair of
same-color ordinary neighbors would agree all3, and other
neighbors could only be U with zero agreement. This implies
both degree2 adjacent U (triangle) or leaf attached degree2
(forbidden). Thus ordinary adjacent rows distinct colors,
and every length2 ordinary path has three distinct colors.
Induced ordinary graph (exclude T and U) is paths and cycles
with 3-periodic colors, cycles lengths divisible3.

C column disagreement counts are 11/12 (balanced), or one
10/13 (unbalanced if a=0). Without U total=21+2|T|, so |T|
6,7,8 before packing. Packing covers 4|T|−deficit_T<=21,
so 8 impossible. If |T|7 then deficit_T=7, all14 outside
cubic have exactly one T neighbor, leaving 2-regular ordinary
graph on14, impossible if all cycles divisible3. Thus |T|6;
ordinary color counts (5,5,5) or permutation(4,5,6).
With U all C balanced and total=22+2|T|, so |T|6 or7;
fixed U mask110 (coordinate permutation WLOG), check final
per-coordinate counts |T|+color_count+U_bit in {11,12}.
Every cubic vertex uncovered by T neighborhoods must be
U or in N(U), and T cannot include cubic neighbor of U.
Enumerate all disjoint N(T) sets of size6/7 with deficit
budget; each ordinary component six periodic colorings
(singleton3), exact local agreement-mask disjointness and
color counts. 2167418 ->240989. Independent exact-cover
branch on uncovered cubic with U fixed, direct coloring of
ordinary square graph (rather than path permutations)
identical survivor list in87.16s. Main filter17.72s.

## Outside 18-coordinate rank and column restrictions
Enumerate all feasible raw C triples, sorted coordinate
permutation, record full deficit D_C=Σ(132−k*(23−k)).
Independent exact-cover/color replay identical 363699 triples
on240989 graphs. For any raw C triple, use residual row
differences to x (and y−x), all even length21. For ordinary
q(full row)=1, U q=0 choosing x at distance12 if U present.
Outside 18 coordinates, opposite endpoint y−x all1, so
binary dot Gram M on22 rows:
M_ij=(i!=j)*(1 xor A_16ij xor [i=U] xor [j=U])
       xor dot(C_i,C_j) for residual i,j.
M_i,21=1 except U0, M_21,21=0.
If no U and D_C=0, possibly a single internal d12 edge uv,
which toggles M_uv and M_vu (relative q_i unchanged).
Otherwise no internal edge. Necessity rank(M)<=18.
For rank20 base a single rank2 perturbation can drop to18
only when e_u,e_v in image of M and inverse-pairing 2x2
matrix on them equals [[0,1],[1,0]]. Verified directly by
recomputing rank under every eligible edge (not d16, not
common neighbor, not co-C7), independent survivor sets match.
240989 ->55540 graphs, 66597 surviving raw triples. Main1.75s.

If updated M rank18, actual outside matrix X has full column
rank18, so image(M)=image(X). Each normalized residual
column w (or complement), augmented y-relative bit1, must
belong to image(M); all permitted actual columns must span
dimension>=18. If rank<18 retain all patterns (safe).
For a=0, residual outside cut deficit<=2−D_C;
for a1 all balanced. For each raw triple and possible edge,
filter remaining patterns accordingly. Keep union of rest
patterns and valid C triples across alternatives; safe
relaxation (doesn't require one matching assignment).
Independent replay uses direct rowspace basis membership
rather than left-nullspace tests; all12 chunks identical.
55540 ->32320 graphs, 18508611 allowed patterns ->
1996449 rest patterns, 36176 normalized triples.

## Exact two-stage LP and complete coverage
For D1, full cut deficit<=2. Residual minority k=10−e
max e2 (agreement can save2e), cap6. Threshold constraints
Σ(e(e+1)−2max(e−v,0))<=2+6v for v0..3.
Grouped path LP (see GROUPED-PATH-LP.md) first: 41972 exact
dual certificates on55540 graphs. Remaining13568: 4760
outside-column structure impossible, 8808 exact two-block
LP duals (all pair distance constraints), no open.
The two-block LP has 18 remaining-column multipliers sum18,
one C-triple-choice convex combination sum1, nonnegative.
Distance bounds: d16 graph edges exactly16, common-neighbor
pairs10, other pairs [10,14]. Total full cut deficit<=2.
Exact certificate y>=0:
18 min_rest y*A_rest + min_triple y*A_C − y*b >0.
Independent replay all18508611 full column patterns, all
grouped/structured/block certs, complete coverage.
Thus r1 p28 q16 impossible; combined with r1 p29 proof,
ALL t10 with a d18 pair excluded. Remaining r0 p31/p32 and
t0..9 open.
