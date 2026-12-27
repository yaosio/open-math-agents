# The 18/30 hyperplane cut is impossible for a centroid-zero 48-point basis, conditional on no size-16 cut

This note audits and extends the parent agent's zero-fibre-centroid argument. Assume A is a 48-point difference basis in F2^10 with XOR centroid 0, global nontrivial Walsh magnitude <=12 (the parent is separately investigating size16 extremal cuts), and maximum pair multiplicity <=9. Suppose some hyperplane has an 18-point side B and a 30-point side T. Translate their affine cosets to copies of G=F2^9. As both sizes even, their XOR centroids agree, denote this vector by s.

Ordinary cross convolution B*T=1+e with e>=0 integral and mass28. Each e(q)<=8 by maximum pair multiplicity. For a nonzero character of G let x=Bhat, y=That. The global Walsh magnitudes x+y and x-y are <=12, hence |x|+|y|<=12. Moreover ehat=x*y and |ehat|<=28.

## Case s=0 (parent's proof)

Both x,y are 2 modulo4, so one has absolute value2 (both >=6 gives product>=36). Therefore (xy)^2=4(x^2+y^2-4), and |xy|<=20. Parseval on G yields sum_q e(q)^2=168 exactly. Every hyperplane has e-mass strictly between 0 and28 (since |ehat|<=20), so e support affinely spans 9D and has >=10 points. Even the weaker >=9 support condition leaves exactly one partition of 28 into positive integers <=8 with square sum168, namely (8,7,7,1,1,1,1,1,1). This has only nine points, contradiction. Pure integer enumeration in verify_18_30_partitions.py.

## Case s!=0 (new extension)

For all 255 nonzero characters annihilating s, x,y are 2 modulo4, and (xy)^2=4(x^2+y^2-4) as above; xy is one of ±4,±12,±20.
Put m=m_B(s)+m_T(s), where m_X counts unordered pairs of elements of X with difference s; known m<=9. By orthogonality on the annihilator, including the zero character,

 sum_(χ(s)=1) (x^2+y^2) = 256(48+2m),

where the notation χ(s)=1 uses multiplicative characters. Removing x0^2+y0^2=18^2+30^2=1224 gives

 sum_(χ(s)=1,χ!=0) (xy)^2 = 40176+2048m.

Define f on G/<s> by f(q)=e(g)+e(g+s) for either lift g. Its Fourier sums equal the e Fourier sums over the annihilator. Thus

 sum f=28, sum f^2=(28^2+40176+2048m)/256=160+8m.

Each nontrivial Fourier sum of f is ±4,±12,±20. Consequently every affine hyperplane of the 8D quotient has f-mass in {4,8,12,16,20,24}. In particular support affinely spans 8D, and its weighted affine evaluation binary code (coordinate q repeated f(q) times) is doubly even and rank9.

Let its distinct support weights be p_1>=...>=p_t>=1, O the number of odd weights. The following necessary conditions are exact:

1. t>=9 by affine spanning.
2. p_1<=12: translate the heaviest point to zero; all linear weights are still divisible4. Delete zero columns corresponding to this heaviest point. The rank8 doubly-even code is self-orthogonal and hence length>=16.
3. p_1+...+p_8<=24: any eight distinct support points lie in an affine hyperplane, and its mass is <=24.
4. O<=2(t-9): restriction of the rank9 affine evaluation code to the odd multiplicity positions remains self-orthogonal (mod2 inner products equal the replicated inner products). The restriction has rank at least 9-(t-O), but at most O/2.

Enumerate integer partitions of28 with these conditions and squared sum 160+8m for 0<=m<=9. The standalone exact integer script leaves precisely:
- (12,2,2,2,2,1^8), O=8,m=1;
- (12,1^16), O=16,m=0.

Both impossible by the Reed–Muller minimum-weight constraint on f mod2 (parent's insight):

Projection of B,T into G/<s> has indicator multiplicities mod2 of even total and XOR zero. In the binary group algebra their polynomials lie in augmentation ideal I^2 (expansion in products of 1+g_i shows the degree0,1 coefficients vanish). Thus their convolution lies in I^4. Projection sends the all-ones function on G to zero mod2, so f mod2 lies in I^4 too.

Identify the group algebra over an 8D binary group with coefficient functions on F2^8. Each basis product of |J|>=4 coordinate factors (1+g_i) is the indicator of a coordinate flat of dimension |J|, a polynomial of degree <=4 in the coefficient-locus bits. Hence I^4 lies in the degree<=4 Reed–Muller code.

A nonzero Boolean polynomial of degree<=d in n variables has support size>=2^(n-d). At equality its support is an affine (n-d)-flat. Self-contained proof: for any nonzero direction derivative, its degree is <=d-1 and on the (n-1)-dimensional quotient its support size is at least 2^(n-d) by induction. The derivative quotient weight is at most the original support size (one per pair with exactly one occupied point); constant polynomial case is trivial. At equality, for every direction with nonzero derivative there can be no pair with both points occupied, so the support is disjoint from its translate. A direction of zero derivative leaves support invariant. Thus every translate either equals the support or is disjoint, so the support is a coset of the translation stabilizer, with dimension n-d. This also proves the lower bound via induction using any nonzero derivative unless polynomial is constant.

Now f mod2 support size8 is impossible; size16 must be an affine 4-flat. In the latter partition the additional heavy support point gives affine span dimension at most5, contrary to span8. This closes the nonzero common-XOR case.

The result uses the previously proved global bound m_g<=9 and the separate no-|W|16 premise. It does not settle centroid-nonzero A48, nor does it prove size16 cuts impossible.

# Extension: different fibre XORs, including independent XORs

In fact the preceding proof for a common nonzero XOR uses only the
annihilator of the span of the fibre XORs, not their equality. Thus it
also excludes one XOR zero, the other nonzero. For independent XORs,
put D=span(s_B,s_T), dimension2. Let f be the pushforward of e to
Q=G/D, dimension7. On D-annihilating characters the same identity
(xy)^2=4(x^2+y^2-4) holds. Write
m_D=sum_{h in D\{0}}(m_B(h)+m_T(h)) (<=27).
The character orthogonality calculation gives
sum f=28, sum f²=144+8m_D. All hyperplane masses lie in
{4,8,12,16,20,24}. As before, the affine weighted evaluation code
is doubly even; f mod2 lies in I^4 because both projected sets have
even size and zero XOR. Thus the odd support is empty or has >=16
points.

The same inequalities as before but in dimension7 are:
t>=8, p_1<=14, sum top7<=24, O<=2(t-8).
Enumerating integer partitions of28 satisfying these and
144<=sum squares<=360, congruent144 modulo8, leaves five:
(13,1^15), (12,1^16), (11,3,1^14) and (12,2^8), (10,4,2^7).
The first three have odd support size16, which must be an affine
4-flat; adding at most one point cannot span seven dimensions.
The two all-even partitions have m_D=4 and m_D=0, respectively.

Write r=f/2. Its support consists of nine points, affine rank7
(eight-dimensional augmented evaluation rank); the unique affine
dependence is the eight odd-multiplicity points, because every
weighted hyperplane mass of f is divisible4. Thus the eight odd
points form an affine circuit spanning a 6-flat, with the even
point outside the flat. Up to affine relabeling take the even
point as 0 and the odd points as {64,64+e_i (0<=i<6),127}
in binary coordinates. For r=(6,1^8) the even point has weight6
and all others1. For r=(5,2,1^7) the even point has weight2 and
one odd point (chosen 64) has weight5 while all others1.

## Quadratic augmentation identity

Let b,t be the projected multiplicity functions of the original
fibres on Q, integral and bounded by 4 in each coordinate.
Their convolution is 4+2r (4 is the constant function).
Both have even size and zero XOR. In the mod2 group algebra each
has no degree0 or degree1 component in augmentation basis
Y_i=1-g_i. Write B,T for their homogeneous degree2 components.
Since their product is zero mod2, B∧T=0 in the exterior algebra
(over F2, the square-free augmentation graded algebra).

Over the integral group ring modulo4, Y_i²=2Y_i. The degree0
coefficients of b,t are 18,30; degree1 coefficients are even.
In the degree2 coefficient of b*t, modulo4 the only terms
remaining are b_empty*t_degree2 and t_empty*b_degree2.
Indeed disjoint degree1 terms both even contribute multiples4;
terms with common variables carry 2 per shared variable, and
all other terms of union size2 similarly vanish mod4. The
constant function 4 contributes zero mod4. Dividing by2, the
degree2 component R of r is therefore B+T.

R has alternating rank6: translate and linearly map the odd
circuit to {0,e_1,...,e_6,e_1+...+e_6}; its coefficient on
Y_iY_j for distinct i,j<=6 is 1, and all other pairs are zero.
The resulting 6x6 off-diagonal-ones matrix is invertible over F2.
Translation of the circuit does not affect its degree2 component
since its cardinality and XOR vanish.

Consequently B∧R=B∧B+B∧T=0. In dimension7, a rank6 2-vector
R=e_1∧e_2+e_3∧e_4+e_5∧e_6 has one-dimensional kernel under
multiplication Λ²→Λ⁴: its three diagonal-pair coefficients have
to agree, and every other pair is forced zero by multiplying
with a complementary full symplectic pair (the corresponding
four-set has exactly that full pair, so no cancellation).
Thus B=0 or B=R, and one of B,T is zero.

The corresponding projected multiplicity-weighted linear
evaluation code is self-orthogonal: degree1 and degree2
augmentation coefficients give zero diagonal and off-diagonal
inner products. For that factor of size n=18 or30, all weights
w(χ) are even and the function w(χ)/2 mod2 is linear (because
the code is self-orthogonal). Translating that factor by the
vector representing this function makes all linear weights
divisible4, as n/2 is odd. Translate the other factor by the
same vector to preserve cross convolution. Hence its Fourier
value x_χ is congruent n modulo8 at every character.

## Exact small Farkas closure

For each of the two fixed r shapes and either factor n=18,30
being the self-orthogonal factor, for all 127 nonzero χ:
- The Fourier product x_χ y_χ equals fhat(χ), known exactly.
- Its absolute value is 4,12 or20.
- Both hats are 2 mod4, so the absolute factorization is
  either (2,|fhat|/2) or its swap.
- The sign of x is uniquely determined by x≡n (mod8);
  y is then fixed.

Thus at most one binary choice per frequency determines all
projected occupancies by inverse Walsh transform. Relax these
choices to [0,1]. Occupancies are nonnegative and <=4;
if m_D=0, occupancies <=1. Parseval requires
sum x²=128(n+2m_b), where m_b counts pairs in that factor
whose difference lies in D\{0}, so m_b=0..m_D. The squared
Fourier sum is linear in these frequency choices.

The resulting 12 LP instances are infeasible. Every instance
has an exact Farkas certificate: nonnegative integer
multipliers combine all inequality left sides to zero and
right sides to a negative integer. These are stored in
18_30_projected_even_cert.json; the generator uses SciPy only
to propose multipliers, then verifies exactly. Independent
pure Python replay verify_18_30_projected_even.py uses only
integer arithmetic with no external packages.

Conclusion: an 18/30 cut is impossible in **all** 48-point
bases with no global Walsh magnitude16 and the established
maximum pair multiplicity9. This does not exclude 19/29 cuts.
