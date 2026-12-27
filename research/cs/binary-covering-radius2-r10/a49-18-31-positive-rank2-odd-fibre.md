# Additional special-branch reduction for A49 18/31: positive rank2 q_T

This note is partial, not an exclusion of all positive rank2 q_T.
Assume the same 18/31 setup as the accompanying doubly-even-odd-fibre
note: ambient nontrivial Walsh magnitudes <=13, B18 with XOR0,
normalized T31 with XOR0, T'=T+delta0 mass32, F=e+B mass64,
B*T'=1+F. Define Boolean quadratics q_B,q_T by half the even
linear evaluation weights modulo2.

When q_T nonzero, T' nontrivial Walsh z belongs to {-8,0,8}
on q_T=0, and to {-4,4,12} on q_T=1 (z=-12 would mean
That=-13, impossible since |Bhat|>=2). In particular Fhat=Bhat*z
is among 0,±8,±16,±24,±40,±48. Suppose q_T has polar rank2,
positive (hyperbolic) type and zero restriction on its radical.
Then q_T=uv in suitable linear coordinates; its zero set is
the union of two distinct linear hyperplanes of H*.

## Projected q_T=0 quotient of dimension8

Project along the annihilator line of either zero hyperplane.
The resulting B',T'',F' functions are nonnegative integers of masses
18,32,64, with B',T'' even evaluation and T'' doubly-even.
Nontrivial T'' Walsh values are 0,±8 and F' Walsh values 0,±16,±48.
The projected B' hat is ≡2 mod4 and global cap13 remains valid.

As in the 9D proof, the affine code of F' admits weights
{0,8,24,32,40,56,64}; weight8 words plus zero form linear
subcode, whose nonzero characters are the extreme set R\0.
Translate B',F' simultaneously to make all extreme Fhat +48,
implying T''hat=+8, B'hat=+6 there. Let q be projected q_B,
and U the quadratic sign transform of T''. Then if R has
dimension r>0,

   F'/2 = U + (1/8)(2^r 1_(R^perp) − 1)

on this group of size256.

U is always multiple 1/4 in every coefficient. Indeed the
quadratic phase kernel has coefficient magnitude 2^(-s) and
support coset dimension2s, s<=4. For s<=2, trivial. For s=3,
its support is an affine codim2 coset; T'' mass on every such
coset is even (self-orthogonal evaluation code, even pair
intersections), so signed numerator even. For s=4 the support
is full dimension8; signed numerator divisible4 because T''
has total32 and the mod2 sum of any degree<=2 Boolean polynomial
on T'' is zero (doubly even implies centroid and pair moments
zero). Thus in all cases U multiples1/4. The displayed correction
has odd numerator/8, contradiction to F'/2 half-integral.
Therefore k=0: no F' |hat|48 on either projected hyperplane.
Since every global |Fhat|48 has q_T=0, this excludes all such
global extremes for the positive rank2 q_T branch.

With k=0, F'/2 equals U, nonnegative quadratic phase transform.
The mass/energy uncertainty argument of the main special-case note
forces each nonempty T'' coset over the phase-kernel span L
(dim 2s) to have mass >=2^s, strictly > if it contains repeats
(i.e. any multiplicity >=2).

### Projected q_B rank4 excluded

Here phase span dimension4, quotient group M16. Projection Tbar
has mass32, all occupied multiplicities >=4, so sum squares>=128.
All its nontrivial Walsh magnitudes are <=8, giving Parseval
upper (32²+15*64)/16=124, contradiction.

### Projected q_B rank2 excluded

Here phase span dimension2, quotient group M64. Normalize q_B
on its radical by translating B',F' simultaneously (the radical
restriction is linear). Then F' projects to2 Tbar on the
quotient, and A=Bbar−2delta0 is signed integer mass16 satisfying
A*Tbar=4 (constant). Nontrivial Fourier values of both are 0,±8:
for A this follows from Bbarhat≡2 mod8 and |Bbarhat|<=12.
Their nontrivial Fourier supports are disjoint, so
sum A²+sum Tbar² <= (16²+32²+63*64)/64=83.
These sums are even integers. Minimum from A signed integer mass16
and Tbar nonempty occupancies>=2 is16+64. The only possibilities
for sum Tbar² are64 or66; 66 impossible since each nonempty
multiplicity t contributes t(t−2) to the excess over2*mass,
and if positive this is >=3. Hence Tbar=2C for a 16-point subset C,
and sum A² is16 or18.

C has full affine span6 and all nontrivial Walsh values 0,±4.
Parseval gives exactly48 nonzero values. C even evaluation gives
quadratic q_C=w_C/2 mod2, equal to1 exactly where C nontrivial
Walsh value is ±4. Thus q_C has weight48 in dimension6, so is
rank2 elliptic: its zero set is a codimension2 linear subspace.
By constant tiling A*Tbar=4, A Fourier support lies in this
subspace. Therefore A invariant under the 2D annihilator, and
its squared norm divisible4, necessarily16. Since A integral
mass16, this forces binary nonnegative. Divide out the annihilator
(constant masses on its cosets, not summing): resulting binary
function on dimension4 has mass4 and nontrivial Walsh magnitudes
<=2 (Ahat divided4), so it affinely spans4 requiring at least5
points. Contradiction.

### Consequences for original q_B

Restrictions of a quadratic polar form to a hyperplane have
rank equal to or two less than original. Since projected
ranks2 and4 are both impossible, original q_B rank4 is
impossible (either projection). Original rank2 must restrict
to rank0 on both q_T=0 hyperplanes; its radical must then be
their common intersection, giving the same rank2 polar form
as q_T, and q_B+q_T is linear. Translate B,F to make q_B=q_T.

For either projected q_B rank0, normalize its linear part away
by translation. Its affine evaluation code of B18 then
has dimension9 in length18 and is self-orthogonal (all linear
weights mult4, ones orthogonal to all words), hence self-dual.
If any projected B columns repeated, the dual would contain a
weight2 word, and so would the code itself. That weight2 word
corresponds to a Walsh magnitude14, violating |Bhat|<=12.
Therefore no B pair difference lies on either projection
annihilator line in this original rank2 subcase. In particular
B fibres modulo their span have size<=2, possible doubles only
along the third direction. This is a strong structural reduction,
but not a complete exclusion.

Original q_B ranks6 and8, and this constrained rank2 subcase,
remain open in positive rank2 q_T. Negative or balanced rank2
q_T, higher ranks, and nonzero XOR B are outside these results.
