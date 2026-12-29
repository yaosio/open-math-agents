# A necessary monotonicity constraint for arbitrary rational-row libraries

This is a structural necessary condition for any flat output using a
fixed finite library of rational sign rows, even if row assignments
are arbitrary and no progression frequencies are assumed to exist.
It does not solve the unrestricted conjecture or exclude every library.

Write F(x)=prod_k f_k(x^k) as usual. Assume coefficients of F are
uniformly bounded and the f_k come from a finite rational library.
The zero-sparsity lemma of LTS note 1578000 implies that row types
with interior zeros occur only O(log K) times up to K. These have
zero logarithmic density, with sum over exceptional k of 1/k finite
(by summation by parts). The other types are zero-free integer
rational unit series, hence cyclotomic rational by the lattice and
Kronecker argument in DYADIC-CHAIN.md. Write their Euler factors
f_i(y)=prod_d (1-y^d)^(e_{i,d}) with finitely many integral exponents.
Only finitely many d occur across the library.

Fix any prime p. Along some sequence of real T→∞ the logarithmic type
frequencies
$$
\mu_{j,i}=\lim_{T\to\infty}
\frac{p^{j+1}}{(p-1)\log T}
\sum_{\substack{k\le T, v_p(k)=j,\ f_k=f_i}}\frac1k
$$
exist simultaneously for all j≥0 and library types. This follows by
a diagonal compactness subsequence because each coordinate is bounded.
The total over nonexceptional types is 1 for each j (harmonic density
of valuation j is (p−1)/p^(j+1), and exceptional types contribute zero).

Define
$$
v_s=\sum_{j+r=s}\sum_i\mu_{j,i}
\sum_{d:p\nmid d} e_{i,p^r d}/d,
\qquad
A_J=\sum_{s\ge0}p^{-|s-J|}v_s.
$$
The sequences are bounded, because only finitely many r and d occur.
A necessary condition is
$$
0\le A_0\le A_1\le A_2\le\cdots,
\qquad
v_s\longrightarrow v\ge0.
$$
The proof below derives this from all primitive p-power radial bounds,
without supposing equidistribution or periodicity in k.

## Proof

For J≥0 average the real log modulus of F(r ζ^u) over all primitive
p^(J+1)-th root twists u. Let r=exp(−t), and call this average G_J(t).
For J=−1 set G_{−1}(t)=log|F(exp(−t))|. Flatness gives a common
upper bound log(C/(1−exp(−t))) except at isolated zeros, where the log
is −infinity. Thus for every J≥−1,
$$
\\limsup_{T\to\infty}\frac1{\log T}\int_{1/T}^{1} G_J(t)dt\le0.
$$

For an Euler factor 1−x^(km), let s=v_p(km). If s>J, primitive
p-power twisting leaves the factor unchanged, and its averaged
logarithm integrates on (0,infinity) to −ζ(2)/(km). If s≤J, the
normalized primitive norm is
$$
\frac{p^{s-J}}{p-1}\log\left|
\frac{1-\exp(-km p^{J+1-s}t)}{1-\exp(-km p^{J-s}t)}
\right|.
$$
Indeed the primitive p^(J+1)-th roots raised to km give each primitive
p^(J+1−s)-th root p^s times, and
Φ_{p^h}(z)=(1-z^{p^h})/(1-z^{p^{h-1}}).
The integral of log(1-exp(-u)) is −ζ(2), so the integrated
normalized norm is ζ(2)/(km) · p^{-1} p^{2(s-J)}.

We justify passing from the truncated t-horizon to logarithmic
densities. Each of the finitely many row/type/valuation norm kernels
(for fixed J; all valuations >J use the same untwisted kernel)
has absolute size O(1+|log u|) near u=0 and decays exponentially
at infinity, apart from finitely many logarithmic singularities
in the interior for exceptional rational rows. Its full integral
is absolutely finite. For nonexceptional Euler-factor kernels h,
$$
\int_{1/T}^{1}\sum_{k:\text{specified type/class}}h(kt)dt
=\left(\int_0^\infty h(u)du\right)
\sum_{\substack{k\le T:\text{type/class}}}\frac1k+O(1).
$$
For k≤T, the contribution of 0≤u<k/T is
O((1+log(T/k))/T) after dividing by k, summable O(1).
The tail u>k is exponentially small. For k>T, the integral
from k/T to infinity is O(exp(-c k/T)/k), also summable O(1).
Exceptional row terms can instead be bounded in total absolute
integral by a constant times sum_{k exceptional}1/k<infinity,
using the finite library and its finite L¹ norm kernels.
This justifies their omission after dividing by log T.
Tails across valuations j≥j₀ are uniformly O(p^(-j₀)) after
normalization using the bound on harmonic mass of multiples of p^j₀.

Now use the chosen logarithmic-density subsequence in the integrated
G_J bounds. The factor for a fixed j=v_p(k) from type i frequency
is (p−1)/p^(j+1), and the Euler factor index is m=p^r d
with d prime to p. Cancel the common positive factor
ζ(2)(p−1)/p. For J≥0 the resultant inequalities are
$$
\sum_{s\le J}p^{-s}v_s\,p^{-1}p^{2(s-J)}
 -\sum_{s>J}p^{-s}v_s\le0.
$$
Multiply by p^J. Directly from the definition of A_J,
A_{J+1}−A_J equals −(p−1) times the multiplied left-hand side,
so A_J is nondecreasing. The untwisted J=−1 inequality becomes
−sum_s p^{-s}v_s≤0, i.e. A_0≥0. Boundedness gives a finite
nonnegative limit A_*.

Finally for J≥1,
(p+p^{-1}) A_J − A_{J−1} − A_{J+1}
= (p−p^{-1}) v_J, by cancelling every summand off the diagonal
of the geometric kernel. Taking limits gives
v_J→ ((p−1)/(p+1)) A_*≥0, proving the claimed condition.

## Interpretation

For any fixed prime p, the arbitrary assignment of rational row types
must admit logarithmic density profiles whose dyadic (or p-adic)
weighted exponent spectrum has convergent nonnegative tail and a
monotone smoothed version. This is stronger than a radial test
assuming repeated row periods. It is not sufficient for flatness.
For instance a hypothetical density mixture of the two geometric
rows can meet these averaged constraints even though the general
binary-digit sign-row family is already known impossible.

If every cyclotomic type has strictly negative
sum_{r,d:p∤d} e_{i,p^r d}/d, then the Cesàro mean of v_s would be
strictly negative (reindex the finite convolution and average over j),
contradicting the nonnegative limit. If all these totals are ≤0,
v_s→0 and hence all A_J=0 and v_s=0; this gives further exact linear
conditions on densities, but does not rule out all possible libraries.
