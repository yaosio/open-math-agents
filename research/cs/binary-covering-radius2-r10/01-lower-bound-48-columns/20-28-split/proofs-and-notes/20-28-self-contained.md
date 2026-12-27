# A self-contained 20/28 exclusion (apart from prior comparison/size bounds)

This strengthens the published-classification-based proof in codim2-notes.md:
no database of triply even codes is needed. Earlier setup remains:
A is a hypothetical 48-point difference basis with global Walsh magnitudes
<=10 on nontrivial characters and nonzero XOR centroid. For a 20/28
hyperplane cut B,T, project the cross excess e to f on Q=F2^9/D,
where D is the span of their different fibre XORs. Thus |Q|=M=128 or256.
The function f is nonnegative integral, has mass48, and nontrivial Walsh
values 0,±16. Let g=indicator of its nonzero Walsh support, including
the zero character. There are K nontrivial nonzero Fourier values.

As in codim2-notes.md, projected fibre Walsh values on nontrivial χ are
multiples4, with |x|+|y|<=10. Put the Boolean quadratics
q_B(χ)=w_B(χ)/2 mod2 and q_T similarly. (The projected fibre XORs are
zero, so weights are even; integer XOR expansion mod4 proves degree<=2).
Since both fibre sizes are4 modulo8, g=(1+q_B)(1+q_T). Let a,b,c
be the Hamming weights of q_B,q_T,q_B+q_T. Then

 K=M−1−(a+b+c)/2, I=|{q_B=q_T=1}|=(a+b−c)/2.

If m=m_D denotes the sum over nontrivial differences in D of within-fibre
pair counts, the energy inequality derived earlier gives

 (M/8)m ≤3(a+b)+4K−5M+76.

For rank2 D (M128), the signed projection in the character coset
nontrivial on both independent fibre XORs has squared norm
176+8(−m_1−m_2+m_3) >=176−8m. Its pointwise magnitude is bounded by f,
whose squared norm is 18+2K. Therefore m>=ceil((79−K)/4).

We use elementary facts on Boolean quadratic forms. If rank of polar
alternating form is 2r, then the sign Walsh transform of (-1)^q is either
zero or of magnitude 2^(n−r) in dimension n. This follows by squaring a
Fourier sum: for direction h the inner derivative sum vanishes unless
h belongs to the radical of the polar form, when it is ±2^n. The
remaining sum over the radical is either zero or its full cardinality.
Thus quadratic weights belong to {0,M/2,M/2±M/2^(r+1)} (constant term zero).
When q is constant on its radical, the sign Walsh is supported on
the radical annihilator; on that annihilator its sign is the zero-frequency
sign times (-1)^qdual for a nondegenerate quadratic on the polar quotient
(complete the square using the polar isomorphism). If q has a nonzero
linear restriction to its radical, sign Walsh support is a nontrivial
coset of that annihilator.

The small exact script verify_20_28_quadratic_cases.py enumerates all
ordered triples of such weights satisfying nonnegative joint cell
cardinalities and the necessary energy inequalities.

In M128 the only triples have q_B=q_T, of weight32,48,56,64.
In M256 equality triples have weights96,112,120,128,136,144,160,192.
All unequal triples have at least one weight192 and K!=39, except
(160,160,64) with K63.

## Autocorrelation and positive Fourier indicator

By Fourier inversion,

  (f*f)(h) = 2048/M + (256/M) ghat(h),

including h=0 (because fhat(0)^2=2304 and g(0)=1).
In particular every ghat(h) >= -8. A 0/1 function g containing zero
in its support, with all Fourier coefficients nonnegative, must have
support a subgroup: Fourier inversion at 0 and at each support point
requires every character with positive coefficient to give +1 at
that point. Thus its support is exactly the intersection of their kernels.

If q_B=q_T=q, then g=1+q (Boolean complement).
For nonzero h, ghat(h) has magnitude 2^(n-r-1) or0. Unless g support
is a subgroup, some coefficient is negative, and consequently r>=n-4.
For unbalanced weights with support cardinality not a power of two,
it is not a subgroup. For balanced q, if support is a subgroup it is
a hyperplane and q is linear. The other balanced q must have nonzero
linear restriction on its radical and rank<=n−1.

## M128 equality cases

Weights32,48 have r<=2 and g support not a subgroup, impossible by
negative coefficient magnitude>=16. Weight56 has r=3 and q is constant
on its one-dimensional radical. Let S of dimension6 be the radical
annihilator. By completing the square, on nonzero h in S the coefficient
ghat(h) is +8 on singular points of a nondegenerate dual quadratic of
positive type, and -8 on nonsingular points. Off S it is zero.
Thus f*f vanishes at nonsingular differences within S.

Each f support intersection with a coset of S, translated by one
of its points, consists of dual-quadratic singular points whose pair
differences are singular. Their linear span is totally isotropic
under the nondegenerate alternating polar form, dimension<=3;
at most8 occupied points per coset. The radical character has q=0,
hence fhat=±16 on the nontrivial radical, splitting f masses16 and32.
Parseval gives sum f²=18+2K=160. By Cauchy, the two cosets alone
give >=16²/8+32²/8=160, so equality: each support is a full affine
3-flat and its weight constant2 or4. Off S the autocorrelation is
constant16, meaning the two 3-flat direction spaces are complementary:
their sum must cover all 64 off-S differences. A linear character
annihilating the weight4-flat direction but not the weight2-flat
direction has fhat magnitude32, impossible.

Weight64 is balanced. If q nonlinear, negative coefficients force
r=3. Its nontrivial radical character has q=1 and fhat=0, splitting
masses24 and24 on S's two cosets. Sign Fourier support of q lies off S,
so on nonzero h in S the convolution f*f equals16. Writing A,B for
f restricted to these cosets (translate into S), the convolution on S
is A*A+B*B, at zero its value sum f²=144. For every nonzero character
on S, Ahat²+Bhat²=144−16=128, which forces |Ahat|=|Bhat|=8 (the only
two integral squares summing128). Hence individually A*A offzero=8,
sum A²=(24²+63*8²)/64=72. No nonnegative integral function of mass24
has these properties: if max weight>=3, all other occupied weights
must be1 by the offzero convolution cap (2ab<=8), and max weight<=4
since there is another occupied point. Then sum squares<=36. If max
weight<=2, sum squares<=48. Both contradict72.

If q is linear, f is invariant along the annihilator of its kernel,
a line. Quotient by that line gives a function of mass24 on dimension6
with all nontrivial Fourier magnitudes8 (because g is exactly the
kernel). The same mass24, squared norm72 and offzero convolution8
argument excludes it. Rank2 D is completely impossible.

## M256 equality cases

Nonbalanced possibilities with r<=3 and g support not subgroup are
excluded by a negative Fourier coefficient of magnitude>=16, except
the weight192 case where g support is a subgroup; that case is handled
by the codimension-two subgroup argument below (K63, not39).

Remaining equal weights120 and136 have rank8 nondegenerate. For
weight120, sign at zero positive and ghat nontrivial +8 exactly on
dual-quadratic singular points. Thus all differences in f support
are singular, and support affinely spans a totally isotropic subspace
of dimension<=4, with at most16 points. Since mass48 and squared
norm9+K=144 (K135), Cauchy forces exactly16 points of constant
weight3, a full affine4-flat. Its Fourier magnitude48 on a nontrivial
annihilator character contradicts the allowed values.

For weight136 the sign at zero is negative, so the allowed nonzero
differences are dual-quadratic nonsingular points. Translate any
support point to zero. All remaining k points have dual q=1 and
every pair difference q=1, so the matrix of their polar inner
products has ones off the diagonal and zeros on it. Its binary
rank is k if k even, k−1 if k odd, at most8. Thus k<=9, support<=10,
and Cauchy forces sum f²>=48²/10>128=9+119, contradiction.

For balanced weight128, nonlinear q is impossible because rank<=6
and support not subgroup; linear q gives f invariant along a line.
Quotient to dimension7 gives mass24, nontrivial Fourier values ±8,
offzero convolution4 and sum squares (24²+127*8²)/128=68.
Every occupied weight <=2: a weight>=3 with a different occupied
point produces convolution>=6 (there is another occupied point
because a singleton has Fourier magnitude24). Then squares<=48,
contradiction.

## M256 codimension-two subgroup containment

Suppose g support lies in a codimension2 linear subspace. Then f
is invariant under its two-dimensional annihilator. Quotient by
that annihilator: f' has mass12 in dimension6 and nontrivial Walsh
values 0,±4, hence all affine hyperplane masses4,6,8 and affine
span6. Its weighted affine evaluation code C is even [12,7,>=4],
containing the all-one word. Take a parity check matrix of C of
rank5, with all-one row since C is even. Its remaining four rows
give 12 distinct binary 4-dimensional columns because repeated
check columns would give a weight2 word in C. Every nonconstant
affine functional on those columns takes 1 on at least4 columns
(among all16 points it takes 1 on8). Therefore Cdual has minimum
distance>=4. In particular C's weighted evaluation generator has
no repeated columns, so f' is projective and sum f'^2=12.
Parseval now forces (144+16K)/64=12, yielding K=39.

A quadratic of weight192 is rank2 negative type with q(0)=0,
whose zero set is a codimension2 linear subspace (its quotient of
dimension2 has exactly one zero, at0). Hence any unequal weight
triple involving192, and the equal weight192 triple, has g support
contained in such a subspace. The small triple enumeration shows
K!=39 in all these cases, impossible.

## M256 final unequal triple (160,160,64)

The remaining pair has a=b=160, c=64, K=63. q_U=q_B+q_T is a
rank2 positive-type quadratic of weight64: indicator of one affine
codimension2 coset not containing zero. Choose linear coordinates
u,v such that q_U=u v. On each of the four u,v fibres of dimension6,
q_B has the same quadratic part Q (the remaining dependence on
u,v is linear in the other variables plus constant). Both q_B and
q_T have total sign sum −64. They differ exactly on u=v=1;
that fibre's sign sum must therefore be zero, while the other
three sign sums total −64. If rank(Q)>=4, each such sum has
absolute value<=16, contradiction. Thus rank(Q)<=2.

On the u=v=1 fibre g vanishes, and on the other three it is the
indicator of q_B=0. Since these quadratics in 6 variables have
rank<=2, all their indicator Fourier coefficients are divisible16,
including DC (by the quadratic sign magnitude formula).
Consequently every ghat(h) is a multiple of16. The universal
bound ghat>=−8 forces every coefficient nonnegative. Thus g
support is a subgroup, of size K+1=64 and codimension2.
The preceding argument forces K=39, contradiction.

This excludes every 20/28 cut without relying on a classified
code database. The global lower bound still uses the earlier
exclusions and published minimum-distance bounds to force the
existence of a 20/28 cut. The only enumeration here is the small
exact integer weight-triple verifier.
