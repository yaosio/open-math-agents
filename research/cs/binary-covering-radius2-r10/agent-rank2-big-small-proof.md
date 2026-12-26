# Excluding maximal-Walsh rank2 profile (24,8,8,8)

Let A be an ambient 48-point difference basis in dimension10 whose
maximal-Walsh rank is two. Use the setup of agent-max-walsh-rank.md.
On its four quotient labels this gives occupancy either (16,16,16,0)
or (24,8,8,8); this note excludes the latter. The kernel H has dimension8.
Label the big fibre B, and small fibres X1,X2,X3.

Every nonzero quotient shift is exact: the two opposite-pair sumsets
are injective and partition H, with sizes192 and64. In particular all
four internal nonzero difference sets are pairwise disjoint and must
cover H\0. No quadruple with one point from each fibre sums to zero.

For each nontrivial character λ on H, the four fibre Walsh coefficients
satisfy f0*f1+f2*f3=0 and the two other analogous equations. Thus either
at most one is nonzero or all four are nonzero with equal absolute
magnitude and negative product. Any nonzero singleton magnitude is at
most12, since the ambient maximal characters are confined to T and
magnitude14 is already excluded. A shared magnitude can only be2,4,6
(as size8 bounds it, and the corresponding quotient Walsh magnitude is
twice the common magnitude and cannot be16 or14).

Set t_i=XOR(fibre i). All fibre sizes are divisible4, so the parity of
f_i/2 equals λ(t_i). The image of λ↦(λ(t_i)) is a binary linear space
with words of weights0,1,4. Hence all t_i zero, exactly one nonzero, or
all equal nonzero. The singleton case is impossible: the other three
fibres' Fourier coefficients vanish whenever λ(t)=1, making their sets
invariant under t and giving the same internal difference.

## Nonzero common XOR t

Exactly128 characters have λ(t)=1, and all four magnitudes are shared
2 or6 there. Let k count shared magnitude6, and h count shared
magnitude4 on λ(t)=0 (excluding trivial). The absence of a quadruple
sum zero implies, by summing the fourfold Walsh product,
24*8³ = 128*16 + 1280*k + 256*h, so 40=5k+h and k≤8.
For a small fibre its autocorrelation at t is
(2048−2(512+32k))/256=4−k/4, which is a nonnegative even integer
(each ordered pair comes with its reversal). Consequently k=0 or8.
If k0 then every small fibre contains difference t, impossible; so
k8,h0.

The eight common magnitude6 characters form P. In a small8 set, such
a character separates exactly one point from the other seven; call
a point isolated if some affine functional does this. If the set's
affine rank is r, each isolated point gives exactly 2^(8−r) distinct
characters of this magnitude, and these groups are disjoint. Thus
r≤4 is impossible, r7 is impossible (all eight points isolated gives
16), r5 has exactly one isolated point, r6 exactly two. In r5 the
other seven points have affine rank4; in r6 the other six also have
rank4. Indeed an isolated point lies outside the affine span of the
others, and deleting multiple isolated points decreases affine rank
by their number (affine coordinates supporting those points are
independent).

The eight-point character set P is an affine3-flat: for r5 it is
one coset of the annihilator of the affine span direction; for r6
it is a union of two disjoint cosets of the same 2-space. Let V be
the annihilator of its direction (dimension5). Every core of
non-isolated points lies in an affine coset of V, since each character
in P is constant on the core. A rank4 set of six points has at
least12 distinct nonzero differences; a rank4 set of seven has
at least13 (choose an affine basis, normalize to zero and four unit
vectors, and enumerate one or two extras in the 11 remaining points;
replay in agent_rank2_threeplanes_check.py). Three such cores have
pairwise disjoint internal differences in V, exceeding its31
nonzero vectors. Contradiction.

## All four XORs zero

All coefficients divisible4; consequently every shared nontrivial
magnitude equals4. The same quadruple-sum identity gives exactly
24*8³/4⁴=48 shared characters P. Every pair of small fibre mag4
supports intersects exactly in P, and any other nontrivial support
intersection between any two fibres is forbidden.

For a small8-fibre of affine rank r, its full mag8 Fourier support
has size m=2^(8−r), and Parseval gives total nonzero support
(including trivial) 128−3m. Its rank3 case has no mag4, impossible.
The possible ranks are4,5,6: rank7 has nonzero XOR.
All zero-XOR normal forms in these ranks were already classified in
the exact rank checker agent_seven_rank_checker.py and structural
proofs in agent-seven-support-obstruction.md:
- r4 periodic tetrahedron; mag4 support is an affine6-space
  (a four-point affinely independent set in a 3-space has mag2
   supported on an affine plane in dual3; lifting through the period
   gives affine6 in dual8).
- r5 union of affine2-flats of independent directions U,W. Its mag4
  support equals U^perp symmetric-difference W^perp.
- r6 {0,e1,...,e6,e1+...+e6}; mag4 support consists of characters
  whose restriction to its direction space has weight1,2,5,6.

Two rank4 fibres are impossible since two affine6-spaces' intersection
cannot have size48. Rank4 and rank6 are incompatible: take the image
of the rank4 mag4-support affine6-space in the rank6 dual (kernel2).
The image cannot contain0 (mag8 would collide with mag4), and must
have dimension4 or5. To intersect the lifted rank6 mag4 support in48
points, it must contain respectively12 or24 elements of the indicated
weight set. Exact small enumeration of all affine subspaces of
codim2 or1 not containing0 in F2^6 gives maxima10 and16, respectively.

### Two rank5 fibres

Write their direction planes U,W and V,X. All four are pairwise
disjoint away from zero (within each fibre by independence, across
fibres by internal difference disjointness). Their annihilators each
have size64 and any two intersect in16. Expand product of their two
mag4 support indicators:
|P|=64−2s+4g, where s is sum of four triple annihilator sizes and
g is quadruple annihilator size. Since |P|=48, s−2g=8.
Each triple spans at most6, so each triple annihilator size≥4.
Also each contains the quadruple-annihilator, whence s≥4g.
Consequently g≥4 and g≤4; exactly4, and each triple count4.
Therefore the four planes span common physical6-space L and any
three span L directly.

Normalize U,W,V to three coordinate F2² components, and X to their
diagonal (each component map invertible since all triples span L).
In integer masks this is
 U=(1,2,3), W=(4,8,12), V=(16,32,48), X=(21,42,63).
The projected common mag4 set in L* has twelve elements
 {1,2,3,4,8,12,17,20,34,40,51,60}.
It has full affine span L* and zero translation period in L* (direct
12-element calculations in checker). Its lift P in H* therefore has
full affine span H*, and its period group is precisely L^perp.
In particular no rank4 fibre can share P, since its mag4 support
is an affine6-space.

### Remaining ranks

We have excluded all combinations with rank4 (if one rank4, the
others must both rank5, also excluded above). All ranks are5 or6.
If at least one rank6, the supports of three small fibres have sum of
sizes at least104+104+116=324. Their union has size at least
324−2*(48+1)=226 (common intersection comprises P plus trivial).
The big24 fibre has squared Walsh mass 256*24=6144. Remove trivial
576 and 48 shared coefficients of square16: 4800 remains, each
coefficient square at most144. Thus big fibre requires at least34
new support positions, exceeding the 30 positions available.
Consequently all three small fibres have rank5.

### Three rank5 fibres and the big layer contradiction

Applying the pair calculation to every pair, all six direction
planes lie in the same L, since their common P is identical and its
period group determines L. Normalize first pair as above. The
third pair consists of two disjoint planes avoiding the previous
four, with each mag4 support intersection exactly the normalized
P. Enumerate the 651 planes of F2^6 (span each independent pair,
deduplicate) and test their pairs with this property. Unique result
 C1=(17,34,51), C2=(20,40,60).
This is a tiny exact certificate, in agent_rank2_threeplanes_check.py.

Each small fibre has two affine2-flat components of these directions.
Their separation vector projects to some v_i∈H/L (a 2-space). For
characters in L^perp its Walsh magnitude is8 iff they annihilate
v_i. The three small mag8 supports cannot intersect away from zero.
Each annihilator in this 2-space has at least one nonzero character,
so v_i must be the three distinct nonzero quotient vectors.

Split big B into four L layers of sizes n_x. Each exact pair shift
combines B+Xi, size192, and Xj+Xk, size64. In H/L, Xj+Xk has
16 occurrences per coset (their separation directions independent).
For B+Xi each L-coset therefore requires48 occurrences, so
4(n_x+n_(x+v_i))=48 for all x and i (after harmless translation).
This forces every n_x=6.

Fix any of the three small fibres Xi and any big layer B_x.
Let its two direction planes be R,S, with D=R+S a 4-space in L.
In each exact quotient shift and each L-layer, the two sums of
big layers with these two small components must be disjoint.
The projections of those big layers (with the appropriate offsets)
to L/D therefore must be disjoint: if two projected points coincide,
the corresponding R- and S-cosets intersect since R+S=D.
Each projected layer occupies at least ceil(6/4)=2 values:
each D-coset contains four R-cosets, with at most one big point
in each (internal differences avoid R). Since |L/D|=4, each
layer occupies exactly two values.

The small opposite-pair sum in that L-layer is an affine4-flat
with directions from the other two fibre groups. Its projection
onto L/D is surjective, because either of those direction planes
already maps isomorphically to L/D (any three planes from any
two groups span L directly). It supplies exactly4 points to each
D-coset. Thus every D-coset must receive the remaining12 points
from exactly one of the two big-layer + plane sums. This requires
three big-layer points at each of its two occupied projection
values. This holds for every fixed big layer and all three groups.

Now let a,b,c denote physical F2² coordinates in L. The three
projections to L/D for the three groups are c, a+b, a+b+c,
respectively. Write d=a+b. In each size6 big layer, c,d,c+d each
takes precisely two values with multiplicities3,3. If the two
directions of c and d values are equal, the 2x2 multiplicity table
has each margin3, so the diagonal and antidiagonal counts are
even, impossible for c+d. If they are distinct, all four sums
c+d are distinct, so exactly two table cells are occupied, each
of multiplicity3. Thus each big layer comprises two triples in
cosets of fixed plane J={(a,a,0):a∈F2²}.

All eight triples comprising B lie in eight distinct J-cosets
in H. Their internal differences can cover at most the three
nonzero vectors of J, plus at most four differences from each
pair of triples. So |D(B)|≤3+28*4=115. But the three small
8-fibres contribute at most 3*28=84 differences, hence B must
cover at least255−84=171, contradiction.

This excludes every case of rank2 occupancy (24,8³).
