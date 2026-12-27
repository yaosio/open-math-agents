# Two-dimensional quotient parity and moment constraints

Let A be a size N difference basis of F2^10. Fix a two-dimensional
linear quotient; its four fibres are copies of F2^8. Write A_i for
the four translated fibre sets, n_i=|A_i|. Use ordinary convolution
on F2^8, and regard 1 as its everywhere-one indicator. For nonzero
d in F2^2, the ordinary cross convolution is

 C_d = sum_{j<j xor d} A_j * A_{j xor d} = 1+E_d,

where E_d is nonnegative and e_d=sum E_d>=0. Also
sum_i binomial(n_i,2)>=255.

## Parity cuts

In the mod-2 group algebra each indicator X satisfies
X*X=(|X| mod2) delta0. Hence for distinct i,j,k,

 A_j*C_(i xor j) + A_k*C_(i xor k)
   = ((n_j+n_k) mod2) A_i.

If n_j,n_k have opposite parity, substituting C_d=1+E_d
gives 1+A_i as the sum of the two excess convolutions. Counting
support yields n_j e_(i xor j)+n_k e_(i xor k)>=256-n_i.

A second identity: for distinct nonzero e,f, modulo2

 C_e*C_f = (p0+p_(e xor f)) A_e A_f
           +(p_e+p_f) A_0 A_(e xor f),

where p_i=n_i mod2. For odd N the coefficients are complementary,
and all e_d have the same parity. Thus C_e*C_f=E_e*E_f, and
combining with C_(e xor f) leaves the product of the other pair
(the pair with odd total cardinality). Counting support gives

 e_e e_f + e_(e xor f) + n_j n_(j xor e xor f)>=256

for the pair j,j xor e xor f having odd total cardinality.

## Line types and moment relaxation

For dual line {x,y,x+y} with Walsh values a,b,c, the four fibre sizes
are (N+a+b+c)/4, (N+a-b-c)/4, (N-a+b-c)/4, (N-a-b+c)/4.
Enumerate integral nonnegative profiles and apply capacity/parity
cuts. If N is odd translate to centroid zero so each dual weight
is even. For N=48 consider both XOR-centroid zero and nonzero.

'codim2_moment.py' imposes additionally the no-size-16 hypothesis
on every nontrivial hyperplane cut (and excludes all smaller cuts
by capacity/one-dimensional parity). Necessary line-type moment
counts can then be represented by nonnegative variables h_(a,b,c).
Each dual point is on 511 lines and each unordered pair is on
exactly one line. Thus the total line count, first/second moments,
cross-products and a squared-cross-product identity are linear
in h. The fourth moment is bounded by the known four-point plane
count constraints and maximum pair multiplicities. The LP is
feasible in all six considered settings: N48 both centroid
options, N49 centroid zero, 0 in A or not.

This is only evidence that the relaxation is too weak; no inferred
existence claim, and numerical optima are not exact certificates.

Under the same conditional no16 assumption, surviving local line
profiles have min cell >=3 for N48, equality only {3,15,15,15},
and min cell >=1 for N49, equality only {1,16,16,16}.
A simple direct empty-cell proof: if one cell is empty, the three
other cell sizes must have every pair product >=256. Their sum
being <=49 forces smallest <=16, and then either it is <16
(requiring the other two >=18, for total >=51) or it is 16,
producing a size16 hyperplane side. Therefore every hyperplane
fibre conditionally spans its 9-dimensional affine hyperplane.

## Known code bounds

The affine-augmented evaluation code of a difference basis A
has parameters [N,11,d], with minimum distance the minimum
hyperplane side size. Grassl's tables give upper distances
19 at N48 (attributed to Jaffe 1996) and 20 at N49 (residual
chain), see https://www.codetables.de/BKLC/BKLC.php?k=11&n=48&q=2
and https://www.codetables.de/BKLC/BKLC.php?k=11&n=49&q=2.
So if size16 splits are disproved, an N48 basis must have an
18/30 or 19/29 cut (centroid zero forces 18/30); N49 must have
a cut with smaller side 17..20. This narrows further structural
work but is not an impossibility theorem.

## 20/28 cut: further triply-even reduction after excluding all 16- and 18-side cuts

Assume hypothetically A48 remains after independent exclusion of
16/32 and 18/30 cuts. The ordinary 17/31 cut is excluded by
odd-fibre parity. Then every nontrivial Walsh magnitude is <=10.
The published upper distance19 for [48,11] forces a 19/29 cut
and nonzero global centroid. The affine augmented subcode of
even-weight words is a [48,10,>=20] code; the upper distance20
(Grassl, https://www.codetables.de/BKLC/BKLC.php?k=10&n=48&q=2)
forces a 20/28 cut as well.

Take the latter cut B,T of sizes20,28. Both even; their two fibre
XORs are different as the global centroid is nonzero. Let D be
their span in F2^9, dimension1 or2. Project to Q=F2^9/D of
dimension n=8 or7, respectively. Let f be the pushforward of the
cross excess e, whose mass is48. The projected fibre convolution
is 2^dimD+f. For nonzero characters of Q the two projected fibre
Walsh sums x,y are multiples of4, satisfying |x|+|y|<=10. Their
product is zero or ±16, so f has nontrivial Walsh values in
{0,±16}. Every affine hyperplane has f-mass16,24,32, hence the
weighted affine evaluation code is triply even (8-divisible),
self-complementary, min distance16 and rank n+1.

Use the published complete classification of triply even length48
codes containing the all-ones vector by Betsumiya–Munemasa:
https://www.st.hirosaki-u.ac.jp/~betsumi/triply-even/
(their 2012 JLMS paper doi:10.1112/jlms/jdr054).
The complete dimension8 and dimension9 generator matrices in
the source are 1910 and1960 respectively. Filtering minimum
weight>=16 gives 191 and107, respectively. These become f
profiles up to affine transformation because changing the
generator basis with the all-one word singled out changes the
remaining column coordinates affinely.

For each projected fibre, let q(χ)=w(χ)/2 mod2, where w is its
character weight, even by zero projected XOR. This is a Boolean
quadratic polynomial with constant zero: expand the XOR of
coordinate linear forms as an integer polynomial modulo4,
whose linear coefficients are even and degree>=3 coefficients
are multiples4, then divide2. Since fibre sizes20,28 are both
4 mod8, q=0 means the fibre Walsh sum is 4 mod8. For nontrivial
characters, fhat!=0 iff BOTH quadratics q_B=q_T=0. This includes
the trivial character (48 !=0) since both q's vanish there.
Thus find pairs of Boolean quadratics both zero on the nonzero
Fourier support of f, whose Boolean union is exactly its
complement. This is an exact GF2 nullspace calculation followed
by enumeration constrained by linear equations.

A further energy cut: set M=2^n, t_B=wt(q_B), t_T=wt(q_T),
I=|{χ:q_B=q_T=1}|. On q_B=0 characters except zero, the B
Walsh magnitude is exactly4, and similarly for T. On q=1
characters the Walsh magnitude is either0 or8. The latter
can occur only when both q_B=q_T=1, and cannot occur for both
simultaneously. Let L_B,L_T count these abs8 occurrences.
Parseval yields
  64(L_B+L_T)=M(48+2m_D)-1184-16(2M-t_B-t_T-2),
where m_D is the sum of within-fibre unordered pair counts with
nonzero difference in D. Necessarily L_B+L_T<=I.
Apply even the lower bound m_D>=0.

These constraints filter all dimension9 profiles (dim D=1).
For dimension8, only six published profile IDs survive, with
7061 unordered quadratic pairs total:
  ID123: 32 singles,8 doubles, m_D<=0;
  ID125: 40 singles,4 doubles, m_D<=1;
  ID126: 32 singles,8 doubles, m_D<=3;
  ID130: 48 singles, m_D<=0;
  ID131: 48 singles, m_D<=1;
  ID133: 48 singles, m_D<=4.
A subsequent simultaneous cubic congruence relaxation (mod4
of fibre Walsh sums divided4) leaves all these quadratic pairs.
These are necessary conditions only, not feasible instances.

Reproducers: triply_even_20_28.py, triply_even_quadratic_filter.py
and triply_even_cubic_filter.py. The matrix data used has complete
records for dimensions8/9, independently count-checked against the
author's table. Other dimensions are not needed. Important: the
quadratic indicator of nonzero Fourier support includes χ=0.
Omitting it would give a spurious parity contradiction.

### Complete 20/28 closure using the classification, much simpler verifier

No exhaustive quadratic-pair enumeration is actually necessary.
Let tmax be maximum weight of a Boolean quadratic vanishing on
the nonzero Fourier support of f (including χ=0). This maximum
is computed from a GF2 nullspace of at most 36 coefficients,
dimension at most18 in the database. Earlier energy identity
and L_B+L_T≤I imply

 (M/8)m_D ≤ 3(t_B+t_T)+4K−5M+76 ≤ 6 tmax+4K−5M+76,

where K is number of nontrivial nonzero f Fourier values.

For dim D=2, let h_1=σ_B,h_2=σ_T,h_3=h_1+h_2 and
m_i=m_B(h_i)+m_T(h_i). Consider the coset of linear characters
taking odd value on both h_1,h_2. On this coset x,y are both 2
mod4 and |x|+|y|<=10, so one absolute value is2; hence
(xy)^2=4(x²+y²−4). Signed projection g of the cross excess
uses the sign character on D in this coset, so pointwise
|g(q)|<=f(q), and its Walsh magnitudes are those of e in the
coset. Orthogonality yields

 sum g²=176+8(−m_1−m_2+m_3) >=176−8m_D.

Meanwhile sum f²=18+2K by Parseval. Therefore necessarily
m_D>=ceil((79−K)/4). Comparison with the previous upper
bound rules out all 191 dimension8 profiles.

For dim D=1, use m_D>=0. Of the 107 dimension9 profiles, 106
fail the upper bound immediately. The sole survivor (published
code ID69) has K=39, tmax=192, with a UNIQUE quadratic of
weight192 and next maximum weight144. Energy with m_D>=0
requires t_B+t_T>=350, forcing both quadratics to equal that
same weight192 form. Their union then has weight192, not the
required 256−39−1=216: contradiction.

Thus all 20/28 cuts are excluded, using the published complete
triply-even code classification. Independent exact Python
verifier verify_20_28_triply_even.py replays the entire
postprocessing. Optional compact source file triply-even-dims8-9.txt.gz
contains the author database's complete dimension8/9 entries,
whose IDs/counts are checked. No numerical LP or SAT solver
is needed here. This proof still depends on the published
classification completeness, the prior 16/32 and 18/30
exclusions, and the published minimum distance upper bounds;
it is not a Lean proof.
