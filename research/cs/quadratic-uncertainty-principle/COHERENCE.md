# A sharp obstruction to the coherence shortcut

The October 2026 Sinha–Lovitz clustering argument uses a threshold of order
\(1/K\) for pairwise overlap of normalized quadratic phases or cluster codes.
It is tempting to increase this to a fixed constant, or to a larger scale,
to reduce the logarithmic cost of merging. The following exact example
explains why the existing noncancellation estimate cannot simply use such
a larger threshold. It is not a counterexample to the full quadratic
uncertainty conjecture or a claim that removing the logarithmic factor is
impossible.

## A regular family from a finite-field norm

Let \(m\ge1\), \(K=2^m\), \(F=\mathbb F_K\), and \(E=\mathbb F_{K^2}\).
View \(E\) as a binary vector space of dimension \(n=2m\). The field norm
\(N:E\to F\) is \(N(x)=x^{K+1}=x^K x\). It has degree at most two as a
binary vector-valued polynomial: Frobenius \(x\mapsto x^K\) is binary-linear
and multiplication is bilinear. It vanishes only at zero.
Every nonzero fiber has \(K+1\) elements. Indeed for any two nonzero
values \(u,v\in F\), choose the unique square root \(s\in F^*\) of \(v/u\);
then \(N(sx)=s^2N(x)\), so multiplication by \(s\) bijects the fibers of
\(u,v\). At least one nonzero fiber exists, hence all do, and their equal
size is \((K^2-1)/(K-1)=K+1\).

For each binary additive character \(\chi:F\to\{\pm1\}\), let
\(f_\chi(x)=\chi(N(x))\). These \(K\) functions are real signs of quadratic
Boolean polynomials, normalized in the uniform \(L^2\) norm on \(E\), and
all equal one at zero. Character orthogonality gives

\[
\sum_\chi f_\chi(x)=K1_{x=0}.
\]

Their pairwise inner products are exactly \(-1/K\) for distinct characters:
the product is a nontrivial character of the norm, and its average is

\[
K^{-2}\Big(1+(K+1)\sum_{u\in F^*}\chi(u)\Big)
=K^{-2}(1-(K+1))=-1/K.
\]

Thus their Gram matrix has diagonal one, all off-diagonal entries \(-1/K\),
and eigenvalues \(1/K\) along the all-ones vector and \(1+1/K\) on its
orthogonal complement. In particular

\[
\left\|\sum_\chi f_\chi\right\|_2^2=1,
\qquad \sum_\chi\|f_\chi\|_2^2=K.
\]

The ratio is \(1/K\to0\) even though every pair is almost orthogonal.
Consequently a terminal clustering guarantee
\(\|\sum_i v_i\|_2^2\ge c\sum_i\|v_i\|_2^2\) with fixed \(c>0\)
cannot be justified by pairwise coherence \(\mu\le C/K^\alpha\) alone
when \(\alpha<1\) (or even \(\mu\le1/K\)).
The example is an exponential-size singleton representation on its own variables. Padding every phase with unused coordinates preserves the entire Gram matrix and norm ratio even when K is small compared with the ambient dimension. Such padding produces an affine-subcube indicator, not an ambient singleton, so it does not exclude a refined argument exploiting the original problem's target support or low polar rank.

## Coherence obstruction for an arbitrary exact representation

For normalized full-support phases \(f_i\) with \(f_i(0)=1\), suppose
\(\delta_0=\sum_{i=1}^K c_i f_i\) with real \(c_i\).
At zero, \(\sum_i c_i=1\); hence \(\sum_i c_i^2\ge1/K\).
Write \(\mu=\max_{i\ne j}|\langle f_i,f_j\rangle|\).
By \(2|c_ic_j|\le c_i^2+c_j^2\),

\[
2^{-n}=\|\delta_0\|_2^2
\ge(1-(K-1)\mu)\sum_i c_i^2.
\]

If \(1-(K-1)\mu\) is positive, combine with the preceding Cauchy bound;
if nonpositive the resulting inequality below is immediate. Either way,
for \(K\ge2\),

\[
\mu\ge \frac{1-K2^{-n}}{K-1}.
\]

When \(K<2^{n/2}\), this is strictly greater than \(1/K\).
For quadratic phases \(f_i,f_j\), a nonzero correlation is
\(\pm2^{-\mathrm{rank}(B_i+B_j)/2}\), where \(B_i\) denotes the
alternating polar matrix. This follows by averaging the square of the
quadratic character sum over translations: the derivative is linear
with sign, so only the radical contributes; the character is either
trivial or nontrivial there, giving squared bias \(2^{-\mathrm{rank}}\)
or zero. Therefore any exact representation using fewer than
\(2^{n/2}\) phases has a non-orthogonal pair whose polar difference
has rank strictly less than \(2\log_2 K\).

The field-norm example matches the coherence bound exactly when
\(K=2^{n/2}\). It also attains the degree-two equal-integer-weight bound
in PARITY.md. The rank-distance necessary condition alone does not
exclude a large number of tightly clustered phases, which is precisely
why Sinha–Lovitz's structural cluster-elimination argument is needed.

This is an elementary scoped obstruction and exact example, not a new
unrestricted asymptotic result or a claim of priority for norm
constructions.
