# A49 16/33 split: rank ≤6 for even fibre impossible

Assume a 49-point difference basis with 16/33 hyperplane split.
Normalize as in universal-lower-bound.md, so B has16 points, T has33
points, both XOR zero, and (T−δ0)*B=1 on binary9-space H.
Translate B independently into U, its affine span direction, with
r=dim U. This preserves the signed tiling and the internal differences
of B, and leaves T and the distinguished label0 unchanged.

Projection of the signed tiling to H/U forces T occupancy
2^(r−4) in each nonzero coset and 2^(r−4)+1 at zero. In each
nonzero coset, the T fibre is an exact tile complement of B in U.
In a nonzero quotient shift, only T-T pairs contribute to covering U
(all internal B differences lie in U). If the ordinary T fibre size
is k and quotient has M labels, capacity is (M/2−1)k²+(k+1)k.
The excess capacity bounds all coinciding pairs within that shift.

Rank below4 impossible; rank4 would mean B is a forbidden affine4-flat.

## Rank5

Here U has32 points, M=16,k=2, so each nonzero shift capacity34 for
32 targets. A size2 complement has its direction in
D={g:B+g=U\B}. Nonempty D is a coset of the translation period
subgroup of B. Its cardinality p≤4: period≥8 would express B as a
union of at most two cosets of an at-least-dimensional3 subgroup,
hence an affine4-flat.

Color each of the fifteen ordinary size2 T fibres by its pair
direction in D. If two fibres have the same color, their four
cross pairs give only two distinct sums. Thus at most one such
monochromatic unordered fibre pair per nonzero quotient shift.
However fifteen labels colored with at most four colors have at
least 3*choose(4,2)+choose(3,2)=21 monochromatic pairs, exceeding
the fifteen nonzero shifts.

## Rank6, periodic B

Here U has64 points, M=8,k=4, so capacity68 for64 targets. B's
period group P, if nontrivial, must have dimension1: if dim p≥2
then B/P has 2^(4−p) points and affine rank at most 2^(4−p)−1,
implying r≤p+2^(4−p)−1≤5.

In U/P, B' has eight points, rank5, and no nonzero period. Every
ordinary T4 complement projects injectively (its pair directions
avoid the period, which is in D(B)). Its projection is a 4-tile
complement of B' in dimension5. A rank3 tetrahedral 4-tile has
nonzero XOR s. The XOR-period lemma for exact binary tilings
(|tile| divisible4) makes B' invariant under s. For completeness:
every Fourier coefficient of B' may be nonzero only where the
tile coefficient vanishes; precisely half of the tile's points
then evaluate negatively, an even number, so the character
annihilates the tile's XOR. Fourier inversion implies period s.
Consequently all seven projected complements are affine2-planes.

Normalize B' to zero and five unit vectors plus two extras,
enumerating choose(26,2)=325 possibilities. The 0/2/6 possible
complementary 2-direction counts occur respectively225/90/10 times.
This is exhaustive under affine basis change; replay in
agent_rank6_periodic_16tile.py. Seven complements must repeat a projected
2-direction. The original two 4-fibres then sum into at most eight
positions (their projection is an affine plane, with fibres of
size2 under projection). They waste at least eight of their 16
pairs, contradicting capacity excess4.

## Rank6, aperiodic B

The same XOR-period lemma shows each of the seven ordinary 4-tile
complements is an affine2-plane. Their directions are pairwise
disjoint away from zero: if two intersect nontrivially, their sum
has size≤8, wasting at least eight pairs, exceeding excess4.

Thus the seven planes supply 21 distinct directions absent from
D(B), giving |D(B)|≤63−21=42. Choose one plane as vertical and
write B as the graph of f:F2^4→F2² (transversal). Subtract an affine
map from f to make its values at zero and four unit vectors zero.
XOR B=0 forces XOR of all f-values zero, fixing one final value
from the other ten. At most 4^10 normalized maps remain. B has
affine rank6 iff the output values span F2² (at least two
nonzero distinct values). It is aperiodic iff each nonzero
horizontal derivative takes at least two values; there is no
vertical period for a graph. Each derivative value contributes
one distinct difference in its horizontal fibre, so obtain D(B)
by summing the derivative image cardinalities.

The complete normalized enumeration (agent_rank6_16tile.cpp)
has 1,045,506 rank6 maps, of which 1,042,356 aperiodic. Minimum
|D(B)|=47, so none has the required ≤42. Runtime under a second.
No graph clique search is required.

Thus every even fibre B in a 16/33 split of a hypothetical A49
difference basis has affine rank7,8 or9. The higher ranks remain open.

## Rank8 if B periodic

Since B has16 points and rank8, a nonzero period group P has size2
(the rank bound from rank6 case excludes dimensions≥2). Rank9 B
cannot be periodic at all by the same bound. Now B' in U/P has
eight points, affine rank7, and can be normalized to the standard
radius-one Hamming ball in binary7-space: 0 and seven basis vectors.
There are two U-cosets in H; T has layer sizes17,16. Projection
modulo P maps the nonzero layer injectively to a 16-point exact
tile complement of the Hamming ball, i.e. a length7 perfect binary
1-error correcting code.

At the zero U-layer the projected signed function f (from
T0−δ0) may be negative only at zero, with coefficient−1. All other
positive coefficients must be ≤1 if f(0)=−1: for any q≠0,
the translate q+B' has at least one position outside B' (the
Hamming ball has no nontrivial period), where a coefficient2
would already exceed the required convolution1, with no negative
contribution. The equation at zero now demands two positive
unit neighbors e_i,e_j. At e_i+e_j the convolution has both
positive contributions and no negative contribution, impossible.
Thus f is nonnegative. Its coefficients must be ≤1 because it
tiles the Hamming ball exactly. It too is a 16-point perfect code.

Every length7 perfect code is an affine4-space. Elementary proof:
translate one member to zero; distinct codewords have distance≥3.
Each weight2 vector has a unique weight3 neighbor codeword. Thus
weight3 codewords form seven Fano-plane lines (Steiner triples).
The only possible weight4 codewords are complements of these
seven lines: every other 4-set contains a line. All weight5 words
contain a line, hence forbidden. At most one weight6 word is
allowed (mutual distance2); a weight7 word cannot coexist with
a weight6 word. To reach sixteen codewords, all seven complement
lines must be present, along with one word of weight6 or7. But
a weight6 word omits one point, and the complement of a line
through that point is included in the weight6 word, distance2.
Hence the weight7 word is present. This collection is the binary
Hamming code (lines are triples of columns of the seven nonzero
vectors of binary3-space summing to zero, and complements and
all-ones also sum to zero). The unique Fano incidence can be seen
by choosing lines 123,145,167 through point1 and relabeling the
other points so 246 is a line; the remaining lines are then
forced. Also, every 4-set either contains one line or is a line
complement: the 7 lines have 4 supersets each, all distinct
(two lines intersect in one point), exhausting 28 of 35 4-sets;
the seven complements contain no line.

The zero-layer projection of T is therefore supported on a
16-point affine4-code C0 together with the possible extra point
0. The other layer projects to affine4-code C1. In U, the
nonzero internal differences of these layers total at most
2*(15+16)+1 + 2*15+1=94. Indeed the projected differences of the
first layer have at most15 from its code and16 from its extra
point, and those of the second at most15; each nonzero projected
difference has two possible lifts, and one further nonzero
difference in P itself may occur. The periodic B contributes
at most2*28+1=57 differences in U. Consequently at most151 of
the 255 nonzero U directions are covered. Contradiction.

This also excludes periodic B rank8. Remaining possibilities:
rank7 (with or without period), and aperiodic rank8 or9.

## Rank7 if B periodic

Again the period group has size2. B' in U/P is size8, rank6.
Normalize to zero, six independent basis elements, and one
extra element (of weight between2 and6, up to basis permutation).
H/U has four labels, T layer sizes9,8,8,8. Every ordinary layer
projects injectively to a size8 exact tile complement of B'.
The complete translation-normalized complement search
(agent_rank7_periodic_16tile.py) chooses eight points including
zero with internal differences avoiding B's differences. For
extra weights2,3,4,5,6 the complement counts are 6,6,0,0,30, and
every complement is an affine3-plane. Thus weights4/5 excluded.

The root projected signed factor f (from T0−δ0) is again
necessarily nonnegative. If f has coefficient−1 at0, its positive
coefficients are all ≤1: B' aperiodic ensures any q≠0 yields
a translate q+B' not contained in B', so coefficient2 would
violate convolution1 there. The signed tiling corresponds to
a set T' of nine points not containing zero satisfying
T'*B'=1+B'. As in universal-lower-bound.md the graph on B' with
edge differences in T' has degree2, and every vertex with two
neighbors completes a 4-cycle affine plane (two representations
at the opposite vertex must land in B'). Hence B' is union of
two affine2-planes, affine rank≤5, contradiction. Thus f really
tiles B' as an eight-point complement. It too is affine3.

Let W0,W1,W2,W3 be the projected T-complement direction spaces.
Each has seven nonzero directions avoiding internal differences
of B'. The root projected T support consists of its corresponding
coset C0 of W0 together with possible extra point0. All projected
nonzero directions of U/P must be covered by differences of B'
or within a projected T-layer, so by the union of D(B'), the
four W_i\0, and C0.

For extra weights2/3, D(B') size25 and B' has nonzero XOR t.
The XOR-period lemma gives common period t in all four T-complements,
thus all four W_i contain t and their union has at most
1+4*6=25 nonzero vectors. Add up to8 from C0 and25 from B':
at most58<63, impossible.

For extra weight6, D(B') size28, so need35 missing directions.
If C0=W0 then it adds no new nonzero directions, impossible.
Otherwise C0 is an affine coset disjoint from W0. If all four
W_i pairwise disjoint off0, their union covers28, but C0
intersects each other Wi in one point (complementary dimensions),
adding at most5 new directions. If any W_i pair intersect
nontrivially, their union covers≤27. If at least one of W1,W2,W3
is disjoint from W0 off0, C0 intersects that Wi, adding at most7,
still ≤34. Otherwise each of the other three spaces meets W0
nontrivially, and their union has at most7+3*6=25 directions,
plus at most8 new from C0. Contradiction in every case.

Together all arguments exclude B rank≤6 and *every periodic B*
at any rank. Remaining possibilities: B aperiodic of rank7,8,9.
