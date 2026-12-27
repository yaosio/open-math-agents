# A49 18/31 split: exclude the special even-evaluation / doubly-even odd-fibre branch

Assume a hypothetical 49-point difference basis after the earlier
16/33,17/32 exclusions, so all nontrivial ambient Walsh magnitudes
are <=13. Fix an 18/31 cut, with B size18, T size31 in copies of
H=F2^9. Assume XOR B=0 and normalize T by translation so its XOR
is zero. This note handles the branch where every linear character
weight of T is divisible4 (the quadratic q_T is identically zero).
It does not handle other q_T or nonzero XOR B.

Let T'=T+delta_0 as an integer multiplicity function, mass32.
Its nontrivial Walsh values z=That+1 are 0,±8: because T weights
divisible4, That≡31 mod8, and |That|<=13 as a Walsh half of the
ambient cut. (That=15 or -17 is too large.) T' has nonnegative
integer weights 0,1 except possibly 2 at0. T' is doubly even
(every linear evaluation weight divisible4), and affine-span9
since no nontrivial Walsh has magnitude32.

Write B*T=1+e, e>=0, mass46, and F=e+B, mass64. Then B*T'=1+F.
For nontrivial χ, Fhat=xz with x=Bhat ≡2 mod4, y=That=z−1 odd,
and |x|+|y|<=13. If z!=0 then |x|=2 or6, and the |x|6 case
requires z=+8 (y=7; y=-9 cannot accompany |x|6).
Thus Fhat takes values 0,±16,±48. Affine evaluation weighted by F
gives a binary linear code with weights exactly among
{0,8,24,32,40,56,64}; triply even, contains all-one, rank10
because supp F affinely spans9.

## Exclude |Fhat|48 via quadratic phase integrality

Any two distinct weight8 codewords intersect in a multiple4
(triply even and weight formula). They cannot be disjoint
because weight16 is forbidden; hence intersect exactly4 and sum
to another weight8 word. Therefore the weight8 words plus zero
form an equidistant subcode. Each nonzero weight8 word corresponds
to one extreme character |Fhat|48 and its unique affine sign
choosing the small side. Projecting these affine words to linear
characters is injective (constant-one has weight64, not8).
Thus their characters form a linear subspace R (dimension r),
with the affine signs a linear functional on R. Translate B,F
together to make Fhat=+48 on R\0, preserving T'. On those chars
z=+8 and x=+6. For example projecting B to R dual gives occupancy
6+12/2^r at zero and12/2^r elsewhere, so r<=2, though this bound
isn't needed for the contradiction.

Let q_B(χ)=w_B(χ)/2 mod2. Since XOR B=0, weights even; integer
XOR expansion mod4 proves q_B is quadratic Boolean with constant
zero. Translation of B adds a linear term to q_B (since 18/2=9
is odd), preserving its polar rank. At |x|2 we have x/2=(-1)^q_B;
at |x|6, x/2=-3(-1)^q_B. Let U be Fourier inverse of
(-1)^q_B * That' (pointwise multiplication). Then, if r>0,

    F/2 = U + (1/16)(2^r 1_{R^perp} − 1).

Indeed on nontrivial extreme chars, x=6, z=8, q_B=1, and the
correction Fourier coefficient is32; on other chars it is0.

Standard quadratic Gauss sum: if polar rank of q_B is 2s, the
inverse Fourier kernel of (-1)^q_B is supported on a coset of
the 2s-dimensional annihilator of the radical, with coefficients
±2^(-s). This follows by squaring Fourier sums and orthogonality
over the radical. In dimension9, s<=4. If s<=3, U is pointwise
multiple of1/8 because T' is integral. If s=4, the kernel support
is an affine hyperplane: U numerator is signed sum of T' on an
affine hyperplane, even since T' is doubly even. So U is always
multiple of1/8. But the displayed correction has odd numerator
over16 at every point when r>0, contradicting F/2 half-integral.
Therefore r=0, and no |Fhat|48 occurs.

Now F/2=U is nonnegative and equals the quadratic-phase transform
of T'.

## Per-coset uncertainty for this phase transform

Let L be the 2s-dimensional radical annihilator. The kernel lies
in one affine coset of L, so each input L-coset maps to exactly one
output L-coset, preserving its mass and squared norm (kernel total
1, and transform globally orthogonal since sign phase has absolute
value1). Suppose one nonempty T' coset has mass m. Its squared
norm is >=m by integral nonnegative weights, strictly >m if it
contains duplicate0. Every output U coefficient is <=m/2^s
(by absolute kernel coefficients). Since U is nonnegative and has
mass m on the corresponding coset, its squared norm <=m²/2^s.
Consequently each nonempty T' coset has m>=2^s, strictly > if
there is duplicate0.

## Exclude rank8 and rank6

If s=4, L dim8 and quotient dim1. Because T' affinely spans9,
both cosets nonempty, hence each has mass16 exactly; no duplicates.
The equality inequalities above force T' and U each to be
indicators of16 points in corresponding cosets (output entries
bounded1 with squared norm equal mass). In fact both supports are
affine4-flats: on any occupied U point, all 16 phase-kernel signs
on T' support must be positive to attain1. Comparing any two
occupied U points, the ratio of signs of the kernel at their
translated arguments is a nondegenerate polar character on L
(the dual quadratic of the original phase, from completing the
square on the quotient by radical). Thus every difference in
the T' support is orthogonal under that nondegenerate alternating
form to every difference in U support. Both direction spans have
dimension>=4 and their dimensions sum to<=8, so both dimension4
and the supports fill their affine spans.
At least one of the two T' cosets does not contain the added0;
it is an affine4-flat inside T, forbidden by the earlier
no-affine4flat theorem for A49. Contradiction.

If s=3, L dim6 and quotient dim3. T' full affine span forces
at least4 occupied quotient labels. Each mass>=8, so exactly4
labels, each mass8, affinely independent, and no duplicates.
A quotient character separating one such label from the other
three has T' Walsh magnitude16, contradicting 0,±8.

## Exclude rank4

If s=2, L dim4, quotient size M32. Project T' to Tbar, whose
nonempty multiplicities are >=4 and total32, hence sum Tbar²>=128.
But all its nontrivial Walsh values are still 0,±8. Parseval upper
bound (32²+31*64)/32=94 contradicts this.

## Exclude rank2

If s=1, L dim2 and quotient size128. Translate B and F to
normalize q_B's linear restriction to its radical to zero;
q_B gains a linear functional under translation, so possible.
Let Tbar,Bbar denote projected multiplicity functions on the
quotient. As the phase on radical characters is now1, U projects
to Tbar, and F projects to2 Tbar. Projecting B*T'=1+F gives

    A*Tbar=4 (constant function), where A=Bbar−2delta_0.

The signed integral function A has mass16. For each nontrivial
quotient char, Bbarhat≡2 mod8 (q_B radical zero), and |Bbarhat|<=12
from ambient cap13 and odd That. Thus Ahat in {−8,0,8}.
Tbarhat also 0,±8 on nontrivial chars. The constant convolution
forces their nontrivial Fourier supports disjoint. Parseval yields

 sum A² + sum Tbar² <= (16²+32²+127*64)/128 =73.5.

Since A integer even if some negative entries, sum A²>=sum A=16.
Every nonempty Tbar coset has mass>=2 (uncertainty bound), so
sum Tbar²>=64. Contradiction (>=80).

## Exclude rank0

If s=0, q_B is linear. Translate B to make q_B zero. Then all its
linear character weights divisible4, so their evaluation code
is self-orthogonal. Adjoin all-one: still self-orthogonal since
length18 even and each linear evaluation has even weight. But
B affinely spans9 (earlier no16 cut ensures all fibres span9),
so the affine evaluation code has dimension10 in length18,
exceeding the maximum9 of any self-orthogonal binary linear code.
Contradiction.

All cases are exhausted. This is a self-contained exclusion of
the XOR B=0, normalized q_T=0 special 18/31 branch, conditional
on earlier cut exclusions and no-affine4flat theorem. No
classification of triply-even codes needed.
