# Genuine 16/33 tile with B rank7: eliminate rank4/5 layers

Let A49 have the 16/33 split. By earlier low-rank, period and signed
exclusions the even fibre B is aperiodic, and in this genuine branch
T'=T\{0} tiles B exactly in H=F2^9. Assume B has affine rank7;
translate B into its direction space U=F2^7. Projection to H/U
forces four eight-point T' layers C_i, exact tile complements of
B in U.

Each C_i has XOR zero by the tile XOR-period lemma (otherwise B
would have a nonzero period). Consequently possible C_i affine
ranks are3..6; 8 affinely independent points have nonzero XOR.
For any two C_i,C_j, their pair sumset must have size at least56.
Indeed the associated nonzero quotient shift is represented by
two unordered layer pairs (64 possible pairs each), plus the extra
point0 with one 8-layer. Covering 128 U positions permits a loss
of at most8 from either 64-pair sumset. This condition is invariant
under independent layer translations.

The companion rank6-layer argument is in
rank7_perm_neartile.py. The root also excludes the case of four
affine3-plane layers. Thus it suffices to eliminate rank5 or rank4
layers with the normalization below. In both proofs, the fixed layer
X can be independently translated and linearly normalized; all B
normalizations preserve its shape up to affine equivalence and preserve
the required tile/difference geometry.

## 1. A rank5 layer

The unique XOR-zero rank5 eight-point affine shape is a union of
two independent affine2-planes. Normalize to
X=(0,1,2,4,8,16,3,28) in V=F2^5⊂U.
Exact tiling B+X forces B's four U/V layer sizes to be4.
Each layer is an exact complement of X in V. Such a four-point
complement must be a plane: rank3 would have nonzero XOR giving
a period of X, but X is aperiodic (direct check, or its two
nonparallel plane directions imply this). Enumerating the 2-planes
of F2^5, those whose nonzero vectors avoid D(X) consist of exactly
six directions (explicit in script).

Act by AGL2 on quotient labels (all permutations of four labels), so
the four plane directions P0,P1,P2,P3 can be sorted. Translate B
and shear the quotient coordinate basis into V to put the origins
of its first three planes at zero internal offset. Its last plane
has offset s∈V. Choosing different origins inside each of the four
planes before this shear varies s by any vector of
W=P0+P1+P2+P3. Full affine rank7 requires span(W,s)=V, so dim W≥4.
If dim W=5 choose s=0; if dim W=4 there is a unique nonzero coset of
W for s. Thus at most choose(6+4−1,4)=126 normalized shapes. Reject
periodic B, dedup by difference set D(B). The 93 surviving D profiles
are exhaustive for near-tiling purposes (tile complement relation
is D(C)∩D(B)=empty).

For each normalized B, enumerate all eight-point complement
translation classes: normalize one point of C to0, and branch
on uncovered positions of the exact cover by B-translates.
Keep only those with |X+C|≥56. Among these other complements, build
the graph with edge |C+C'|≥56. Three other complements must be
distinct normalized classes (self-sum ≤29) and form a triangle.
Across all93 B profiles, there are zero such triangles.
Exact replay 114,983 nodes,41,124 normalized-origin completions,
0.858 seconds. Script agent_genuine_rank7_rank5layer.py.

## 2. A rank4 layer (all others ranks3/4)

Normalize zero-XOR rank4 X to period-double tetrahedron
X=(0,1,2,4,8,9,10,12) in V=F2^4⊂U.
The two nonzero differences absent from D(X) are g=7,h=15;
their sum p=8 is the period of X. Exact tiling X+B forces B
into eight double fibres on U/V=F2³, each pair having direction
g or h. Both colors occur (B aperiodic). AGL3 acts transitively
on subsets of quotient labels of sizes1,2,3 and on each of two
orbits of size4 (affine plane or affinely independent). The
color classes can be interchanged by an automorphism of X:
a linear shear adding p according to a functional on V/<p>
nonzero at the common g/h image; this preserves X since all its
p-cosets are full. Therefore representative h-color sets are
{0}, {0,1}, {0,1,2}, {0,1,2,3}, {0,1,2,4}.

For each color profile, translate B and shear to set the origins
of layers at affine basis labels0,1,2,4 to zero internal offset.
There remain four residual labels3,5,6,7 with offsets in V
modulo their own pair directions. Write L=span(g,h) (dimension2).
First enumerate residual projections in V/L (four values per
label). They must span V/L for B rank7, equivalently at least two
distinct nonzero projection values. Each residual offset then has
one remaining L-bit modulo its own pair direction. Selecting the
other endpoint as original origin in any basis label shifts these
four bits by the corresponding affine basis coefficient at each
residual label, projected modulo the residual pair direction.
This is a linear four-bit action, fully enumerated over its
16 possible choices. Retain one residual bit tuple per translation
orbit. This gives every possible normalized B shape by the origin
normalization argument, without assuming additional symmetry.
Reject periodic B; dedup by D(B). There are 3,969 distinct
normalized D profiles.

Every other C_i has affine rank3 or4. Such zero-XOR shapes have
all internal differences of multiplicity at least2 (rank3 affine
plane:4; rank4 period-double tetrahedron:2 or4).
They cannot contain p as a difference: if they did, their
projection modulo p would have at most six points, and their
sumset with p-periodic X would have at most 2*4*6=48 positions,
contradicting the necessary56. They already avoid g,h because
both occur in D(B). So each other C_i is transversal to the
L-cosets, and can be normalized to contain0, with no other point
in L.

Enumerate exact 8-tile complements of each B, normalize and
deduplicate by translation, retaining candidates of affine rank≤4
and |X+C|≥56. As in rank5 case, find triangles in the graph of
pair sums≥56. There are zero such triangles across all3,969
D profiles. Replay 255,298 exact-cover nodes,78,456 ordinary tile
completions,8.403 seconds. Script agent_genuine_rank7_rank4layer.py.

This exhausts ranks4/5 of the distinguished layer. With the other
independent affine rank cases, the genuine rank7 branch is ruled
out. Together with the other agents' genuine rank8 obstruction,
the no-full-rank tiling result at rank9, and the previously proved
signed/periodic/low-rank exclusions, no 16/33 hyperplane split of
a 49-point difference basis is possible.

Reproducers consume only small exact normalized searches. The
scripts' optional final tests of internal coverage and translated
opposite-pair partitions are never reached, since no compatibility
triangle exists; the stronger geometric contradiction already
closes all cases.
