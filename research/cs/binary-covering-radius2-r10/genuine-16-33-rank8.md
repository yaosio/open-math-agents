# Genuine 16/33 split: rank8 B fully excluded, and rank7 excludes rank6 layers

Assumptions are the previous 16/33 reductions: after translating
the global 49-point set by its XOR, the even fibre B has16 points
and XOR0, odd fibre T has33 points and XOR0. In the genuine case
0 belongs to T, and T'=T\{0} exactly tiles B in F2^9. Aperiodicity
of B, forbidden affine 4-flats, earlier ranks <=6 and full rank9
exclusions are used as already established.

## Rank8 B forces a triple tiling

Let U be the 8-dimensional affine-span direction space of B,
translate B into U. T' consists of two size16 sets P,Q in the two
U-cosets, with P in U and 0 not in P. Identify Q with its translated
copy in U. Both P and Q exactly tile B in U. Aperiodicity of B implies
XOR(P)=XOR(Q)=0: any exact tile factor of size divisible4 with
nonzero XOR s would force its complementary tile to have period s
via Fourier orthogonality (when its Walsh coefficient is zero,
half its points have character value1, an even number).

The missing coset in internal difference coverage must be covered
by (P+{0})+Q, i.e. (P union {0})*Q=1+E with E>=0 mass16.
Modulo2, the odd size17 factor X=P union {0} squares to delta0,
hence X*E=1+Q mod2. Its support size240 requires the odd support
of E to have size>=ceil(240/17)=15, even, hence16. Thus E is binary.
Parseval and Ehat=Xhat Qhat on nontrivial characters with odd Xhat
give Xhat=±1 wherever Qhat!=0, since E,Q have same size16 and same
squared Walsh norm. XOR X=0 forces Xhat=+1. Consequently E=Q and
P*Q=1 exactly.

Now B,P,Q are pairwise tile complements in U. Their three internal
difference supports are pairwise disjoint (a common nonzero difference
gives two representations of a cross sum). They cover every nonzero
point of U together with the direct singleton contributions P.
By Rédei's no-full-rank-tiling theorem, P,Q each have affine rank<=7
as B full rank8, and neither can have rank4 or smaller by the prior
no-affine4flat theorem. Thus each rank5,6 or7.

## Rank5 factor impossible

Take R=P or Q rank5 with affine-span direction S (size32). Translate
to identify it with a subset of S. The other two tiles A,C each have
8 fibres of size2 over U/S. Their pair directions lie in the set of
h with R+h=S\R, a coset of its period subgroup of size<=4 (period
size>=8 would force R to be an affine4-flat). Exact tiling A+C means
their sets of pair directions are disjoint.

Every nonzero quotient shift has nominal 32 cross pairs internal
to A and C combined, exactly |S|, and only extra direct contributions
P are available. Two size2 fibres of same direction waste2 sums.
If R=P, the extra P points occur in only one quotient label;
all repeated same-direction pairs must have that difference label.
A color therefore occurs at most twice (three distinct labels have
at least two different pair differences). The 16 fibres require
at least eight colors, impossible.

If R=Q, P is one of the other two tiles and contributes2 points
per quotient shift. Thus at most one same-color fibre pair per each
of seven nonzero shifts. But the colors used by A and C are disjoint
and total <=4; their 16 fibres yield at least 24 same-color unordered
pairs (balanced four colors of four each). Contradiction.

## Rank6 aperiodic factor impossible

Take R rank6, span S size64, aperiodic. The other tiles A,C each have
4 fibres of size4 over U/S. Every fibre exactly tiles R in S.
By the XOR-period lemma above it has XOR zero, hence is an affine2
plane. In particular R has an affine2-plane complement in S.
The prior exact normalized enumeration in agent_rank6_16tile.cpp
shows that an aperiodic rank6 R admitting such a complement has at
least47 distinct nonzero pair directions. Thus at most16 directions
inside S are available for the eight planes; they have 24 nonzero
direction incidences. The total number of repeated direction
incidences is at least8, and all repeats are within one tile because
A+C exactly tiles. Sum over plane pairs in the same tile of the
number k of shared nonzero directions is at least8. Each pair with
k=1 or3 wastes respectively 8 or12 of its 16 cross pairs, in either
case >=4k. Total waste across all nonzero quotient shifts >=32.

Every nonzero quotient shift has nominal 64 internal cross pairs
from A and C combined, exactly |S|. Therefore total allowable waste
over those shifts is the number of extra direct P points outside S,
at most16 if R=P and exactly12 if R=Q. Contradiction.

## Rank6 periodic factor impossible

The period subgroup of R is a line V (period dimension>=2 would give
affine rank <=5 by quotient size). Project R to S/V: an 8-point set
of affine rank5. Prior exact complement classification (or small
verify_genuine_rank8_local.py direction enumeration) gives at most
six affine2-plane complement directions. The 4-point projected
complements are affine planes by the XOR-period lemma and aperiodicity
of R/V.

Thus eight A,C projected fibres use at most six projected directions.
Equal projected directions cannot occur across A and C, because
their 16 cross pairs would cover at most8 original points, contrary
to exact tiling. At least two repeated pairs occur within the tiles,
each costing >=8 wasted sums. This already excludes R=Q (budget12).

For R=P, equality with the budget16 requires exactly two repeated
pairs of projected directions, using all six directions, and all
pairs of distinct projected directions within each tile must give
all16 original sums. Cross A/C pairs also give all16 sums.
The local direction enumeration of all rank5 8-point sets modulo
basis normalization: 325 shapes, complement counts 0/2/6 occurring
225/90/10 times. In every one of the ten six-complement shapes,
each of the nine nonzero covered directions occurs in exactly two
planes (verify_genuine_rank8_local.py).

Now take any repeated projected plane L. Each of its three nonzero
vectors h belongs to another used plane L' distinct from L. A fibre
over L or L' is an injective lift of an affine2-plane, so is the
graph of a binary function along period line V. For intersecting
distinct L,L' with shared line h, each projected cross sum has
exactly two representations. Exact16 original sums force the two
representations to differ in the period coordinate, i.e. the lift
derivatives along h in the two fibres must be opposite for every
choice of the two points. Hence both lift derivatives are constant.

Apply this to both copies of L and the same neighbour L', for each
of its three nonzero h. The two lifts of L have the same constant
derivatives on all directions, so are translates of the same affine
plane in S. Their sum has size4, wasting12 pairs rather than the
budgeted8. Contradiction.

## Rank7 P and Q impossible

Their affine-span directions are distinct since their sum tiles
U8. Their intersection is L of dimension6, so quotient U/L is F2².
Each occupies one of the two independent affine quotient lines.
Every cross pair of P/Q fibres must cover L by unique sums; this
forces all four fibres to have size8: each quotient output has just
one pair of fibre labels, whose sizes multiply to64, while each
tile has total16.

The occupancy counts of B over the four quotient labels must
therefore be checkerboard (a,8−a,8−a,a): tiling by P gives opposite
counts along its line sum8, and tiling by Q gives the same along
its other line. B full affine rank8 forces 1<=a<=7, since a=0 or8
would place B in an affine quotient line. In the diagonal quotient
shift neither P nor Q has internal pair differences; B contributes
at most a²+(8−a)²<=50. Extra P direct points contribute at most8.
Total <=58<64 needed to cover that coset. Contradiction.

This closes all ranks of the rank8 genuine branch.

## Independent rank7 B observation: rank6 ordinary 8-point layer impossible

For B affine rank7, the four T' layers C_i have8 points each.
Aperiodicity implies XOR(C_i)=0. If one has affine rank6, its
unique affine dependence is all8 points, so normalize to the
circuit {0,e_1,...,e_6,e_1+...+e_6} in S6. The small exact
complement search verify_genuine_rank8_local.py shows its 30
translation-normalized 8-point complements in S are all affine3
flats. B splits into two of them in the two S-cosets of its
affine-span U7. Their directions L0,L1 are complementary, since
B full rank7. Hence D(B) contains the entire U\S coset as well as
all nonzero directions in L0,L1. Every C_j's internal differences
avoid D(B), so C_j lies in one S-coset and is a graph of a permutation
of F2³ under S=L0+L1.

In each nonzero shift of F2^9/U, the two pairs of C layers have
nominal128 cross pairs and only8 extra direct singleton points.
Each pair individually must cover >=56 of its 64 potential sums.
Exhaustive classification of 8! permutations under AGL3 x AGL3
has four orbits of ranks3,4,5,6. Testing near sums for one representative
of each orbit against all permutations shows only affine+affine
pairs can have >=56 sums (in fact always64). Replay
rank7_perm_neartile.py, ~1.8s. Thus rank6 C_j impossible.
Other rank7 layers of ranks3–5 remain outside this observation.
