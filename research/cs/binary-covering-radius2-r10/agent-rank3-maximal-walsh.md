# Maximal-Walsh rank three is impossible for a 48-point difference basis

This proof assumes the maximal-Walsh setup in `agent-max-walsh-rank.md`,
including the known exclusion of magnitude 14 (the 17+31 hyperplane
split). It completes the rank-three case independently of ranks below
three. The only finite arithmetic checks are 128 and 256 sign vectors,
and the previously established four-tiling geometrical lemma.

Let A have size 48 in the ambient binary 10-space. If maximal-Walsh
T has dimension 3, put H=T^perp, of size128, Q=F2^3.
Every nonzero quotient shift is covered exactly once at each of its 128
ambient positions. Different fibers' internal nonzero difference sets
are disjoint. Let n_x be the eight fiber sizes. Inverse transform of
48,±16 on Q gives just two occupancy profiles:
(16,8,8,8,8,0,0,0) and (20,4,4,4,4,4,4,4).
The sign enumeration also confirms the four size-eight labels in the
first profile form an affine plane not containing the size-sixteen label.

## Profile (16,8^4)

Each of the three nonzero shifts in the plane is represented by two
pairs of size-eight fibers; their two sumsets are injective size64 and
disjoint, partitioning H. The four-tiling theorem of
`agent-support9-tagged-four-tile.md` therefore implies that all four
size-eight fibers are affine 3-flats with pairwise complementary
directions within a common linear 6-space W.

The remaining fiber B of size16 sums with each original fiber to cover
H (the four shifts with its quotient label are distinct, not in the
plane's direction space). It is thus a transversal of the sixteen cosets
of each original direction. Split H into its two W-cosets; B has eight
points in each, and both layers are transversals to all four 3-directions
inside W. The normalized four-direction transversal classification in
`agent_sixfibers_eight_ten.py` proves that each such 8-point transversal
is an affine 3-flat. Consequently, at most 28 original internal
directions and at most 14 B-internal directions lie in W. The cross-layer
B differences are all outside W. Only 42 of the 63 required nonzero W
directions could be represented, contradiction.

## Profile (20,4^7)

Translate labels so the size20 fiber B has label0. Fix a linear
splitting of Q, letting each fiber be a subset of H. For a nontrivial
character λ of H, write F(q) for its signed sum over fiber q, as an
integer function on Q. Then F(0)=Bhat(λ) is even and each other
F(q) lies in {0,±2,±4}. The support of the ambient excess function
lies in H. Therefore all eight Walsh coefficients of F have identical
absolute value w. Since λ is nontrivial, w cannot be16 or14, so
w≤12. By quotient Parseval, sum_q F(q)^2 = w^2.

Translate each small fiber separately to contain zero for its geometry.
It is either a 2-plane, with span U_q and XOR t_q=0, or a rank3
tetrahedron, with span U_q and nonzero XOR t_q. Its nonzero difference
set is U_q\{0} in the plane case, and U_q\{0,t_q} in the tetrahedral
case. Under these harmless translations the magnitudes of F are
unchanged. In particular |F(q)|=4 iff λ annihilates U_q, and |F(q)|=2
iff λ(t_q)=1.

### Total XOR vanishes

The ambient total XOR σ lies in H, since all eight fiber sizes are
even. If σ≠0, consider any λ with λ(σ)=1, so w≡2 mod4.
If a small fiber has F(q)≠0, inversion says w divides 8F(q).
As F(q)∈{±2,±4}, the only allowed w is2. Parseval then allows at most
one small |F(q)|=2, and no |F(q)|=4. The latter also holds when all
small values vanish.

For each small fiber, σ must thus be in U_q, otherwise a character
annihilating U_q could evaluate1 on σ, giving an impossible magnitude4.
Because the seven internal difference sets are pairwise disjoint,
at most one of them contains σ. At least six fibers are therefore
tetrahedra with t_q=σ. Every λ with λσ=1 gives magnitude2 on all six,
contradicting the bound of one. Thus σ=0.

### Flat quotient spectra

Now w∈{0,4,8,12}. If w≠0, write each quotient Walsh coefficient as
w*s_y where s_y∈{−1,1}. Then F(q)=w/8 times the Walsh coefficient of
the sign vector s at q. Enumerating 256 such sign vectors (per w)
and requiring F even integral and the seven small magnitudes ≤4
gives the following complete list of (k,l,b) where k counts small
magnitudes2, l counts small magnitudes4 and b=|F(0)|:

  (0,0,0/4/8/12), (0,1,0), (0,3,4), (0,4,0),
  (3,0,2), (4,0,0), (7,0,6).

In particular k and l are never simultaneously positive. This list
can also be deduced from the eight-point Boolean sign-function
spectra: even sign parity permits one magnitude8 or four magnitude4;
odd sign parity permits one magnitude6 and seven magnitude2.

Write W=span{t_q}. If λ annihilates any U_q, then l>0 so k=0,
hence λ annihilates W. Thus W⊂U_q for every q (the trivial character
also annihilates W).

If dim W≥2, every small fiber's difference set meets W in at least
two distinct nonzero vectors (at most one excluded tetrahedral XOR).
More precisely dim W≤3 since W⊂U_q; for dim W=2 there are only
three nonzero vectors and even two such fibers cannot be disjoint;
for dim W=3 there are seven nonzero vectors and seven disjoint
sets each containing at least two are impossible. Contradiction.

If dim W=1, write W={0,t}. At most one of the seven fibers is a plane,
since each plane would contain t in its difference set. At least six
are tetrahedra with t_q=t. Each of the 64 λ with λ(t)=1 therefore
has k≥6, forcing k=7 and b=6. The Parseval sum of B on H is now
at least 20²+64*6²=2704, exceeding 128*20=2560. Contradiction.

It remains W=0, so all seven small fibers are planes, pairwise
disjoint except zero. For nonzero λ let x_l count characters
annihilating exactly l of these planes; allowed l∈{0,1,3,4}.
Each plane has 31 nonzero annihilating characters, and each distinct
pair of planes spans dimension4, giving 7 nonzero annihilating
characters. Double count:
    x0+x1+x3+x4=127,
    x1+3x3+4x4=217,
    6x3+12x4=294.
Thus x3=49−2x4, x1=70+2x4, x0=8−x4.
The table gives Bhat²≤144 at l0, exactly16 at l3, and zero at l1,l4.
Hence its total squared Walsh mass is at most
    400+144(8−x4)+16(49−2x4) ≤2336,
contradicting Parseval 2560.

Both rank-three profiles are impossible.
