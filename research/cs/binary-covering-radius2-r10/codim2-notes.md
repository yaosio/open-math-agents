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
