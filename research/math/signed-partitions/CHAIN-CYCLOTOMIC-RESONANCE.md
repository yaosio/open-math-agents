# A type-independent cyclotomic resonance for the odd dyadic chains

This is an ordinary all-degree obstruction for a broad class of
sign-chain constructions, not a resolution of Newman's unrestricted
signed-partition conjecture. No density, equidistribution, periodic
assignment, or finite-library hypothesis is needed in the main theorem.

Let
\[
 F_k(y)=1+\sum_{m\ge1}\varepsilon_{k,m}y^m,\qquad
 F(x)=\prod_{k\ge1}F_k(x^k),\qquad \varepsilon_{k,m}=\pm1.
\]
For each positive odd \(a\), group the factors with part sizes
\(a,2a,4a,\ldots\):
\[
 T_a(y)=\prod_{j\ge0} F_{a2^j}(y^{2^j}),\qquad
 F(x)=\prod_{a\ {\rm odd}} T_a(x^a).
\]
These products are valid formally and converge locally uniformly in
the open unit disk, by the bound
\(\sum_{k\ge1} r^k/(1-r^k)<\infty\) for \(r<1\).
Mod two, the finite binary product identity gives
\[
 \overline{T_a}(y)
 =\prod_{j\ge0}(1-y^{2^j})^{-1}
 =1+y.
 \tag{1}
\]
Indeed the finite product is
\((1-y)^{-(2^{J+1}-1)}=(1-y)/(1-y^{2^{J+1}})\) in characteristic two.

## Theorem

Suppose every \(T_a\) is a rational function with all its finite zeros
and poles roots of unity, and constant term one. Suppose the
two-primary parts of the orders of all those roots of unity are
uniformly bounded by \(2^J\) for some integer \(J\ge0\).
Then the output \(F\) cannot have uniformly bounded coefficients.

The odd parts of those orders may be arbitrarily large. Different
chains can be of entirely unrelated types.

### Proof

Normalize each cyclotomic factor \(\Phi_d^*(y)\) to have constant term
one (thus \(\Phi_1^*(y)=1-y\)). Since the \(T_a\)'s have integer formal
coefficients, they are rational over \(\mathbb Q\). The stated
zero/pole assumption and unique factorization over \(\mathbb Q\) give
\[
 T_a(y)=\prod_{\substack{d\ge1\\ d\ {\rm odd}}}
      \prod_{j=0}^J \Phi_{2^j d}^*(y)^{e_a(j,d)}
\]
with integer exponents and finitely many nonzero terms per \(a\).
Reduction modulo two gives
\[
 \overline{\Phi_{2^j d}^*(y)}
   =\big(\overline{\Phi_d^*(y)}\big)^{\varphi(2^j)}
 \qquad(d\ {\rm odd},\ \varphi(1)=1).
\]
The reductions for distinct odd orders \(d\) have disjoint root sets
in \(\overline{\mathbb F}_2\), because their roots are exactly the
primitive \(d\)-th roots of unity in characteristic two. They are
simple, since \(d\) is odd. Therefore (1) forces, by comparing
valuations at these roots in the rational function over
\(\mathbb F_2\), the following **integer** equalities:
\[
 \sum_{j=0}^J \varphi(2^j)e_a(j,d)
   =\begin{cases}1&d=1,\\0&d>1.\end{cases}
 \tag{2}
\]
Possible cancellations between numerator and denominator after
reduction are accounted for by the signed integer exponents.

Put \(L=2^J\), and let \(\zeta\) be a primitive \(2L\)-th root of unity.
The odd powers \(\zeta^u\), \(u\bmod 2L\) odd, are the \(L\) roots
of \(z^L+1\). Consequently each linear root factor satisfies
\[
 \prod_{u\ {\rm odd}\bmod 2L}(1-\alpha y\zeta^u)
    =1+\alpha^L y^L.
\]
For a cyclotomic factor of order \(2^j d\), the values \(\alpha^L\)
run over the primitive \(d\)-th roots, each with multiplicity
\(\varphi(2^j)\): raising to the power \(2^J\) removes the whole
two-primary part, and permutes the roots of odd order \(d\).
This is valid also for \(j=0\).

Thus, by (2), all odd-order-\(d>1\) contributions cancel in this
product, and \(d=1\) contributes exactly one factor. We obtain the
type-independent norm identity
\[
 \prod_{u\ {\rm odd}\bmod 2L} T_a(y\zeta^u)=1+y^L.
 \tag{3}
\]
It holds as a rational function, including for negative original
cyclotomic exponents.

Now for every odd \(a\), multiplication by \(a\bmod 2L\) permutes
the odd residues. Use (3) at \(y=r^a\), \(0<r<1\), and multiply
over all odd \(a\). The locally uniformly convergent products give
\[
 \prod_{u\ {\rm odd}\bmod 2L} F(r\zeta^u)
    =\prod_{a\ {\rm odd}}(1+r^{aL}).
 \tag{4}
\]
For instance at \(r=e^{-1/K}\) the odd \(a\le K\) on the right
already yield logarithm at least
\(\lfloor K/2\rfloor\log(1+e^{-L})\), which is \(\Omega_L(K)\).

If the coefficients of \(F\) had a uniform absolute bound \(C\),
each of the \(L\) factors on the left of (4) would have modulus
at most \(C/(1-r)=O(K)\). The logarithm of its modulus would
therefore be only \(O_L(\log K)\), contradiction.

This proves the theorem.

## Extension to arbitrary finite rational chain libraries

There is also a complete proof when the \(T_a\)'s belong to a fixed
finite library of **arbitrary rational functions**, even with interior
zeros and non-equidistributed assignments. See DYADIC-CHAIN.md,
Section 3. The additional ingredients are:

1. An integral rational power series of constant term one can be
   represented by integral numerator and denominator with constant
   terms one. This follows from the integral shift lattice of its
   coefficient sequence. A reduced denominator for a holomorphic
   disk series then has all roots on the unit circle by the product
   of root moduli; Kronecker's theorem makes them roots of unity.
   The same holds for the numerator if the series has no interior zero.
2. Under bounded output coefficients, Jensen's inequality makes the
   chains with an interior zero from the finite library sparse:
   \(O(\log K)\) such chains for odd \(a\le K\).
3. Apply the same finite norm as (3). The nonexceptional factors give
   \(1+r^{aL}\) exactly. A radial avoidance argument chooses
   \(r=e^{-t}\), \(t\in[1/K,2/K]\), where the finite rational
   exceptional library contributes at worst
   \(-O((\log K)^2)\) to the logarithm. This cannot offset the
   \(\Omega_L(K)\) baseline.

In particular the result includes uniformly bounded-degree polynomial
chain outputs, but it is not restricted to polynomial chains, or to
row assignments that repeat by a common period. The arguments apply
to arbitrary original rows that produce the specified rational
chains. They do not establish that any general signing must have
rational chains, or rule out chains of unbounded rational complexity
with increasing two-primary root orders. The unrestricted problem
remains open.

## Root follow-up: quantitative growth of two-primary root orders

Suppose all the chain functions are cyclotomic rational as in the
main theorem, but do not assume a uniform bound on the two-primary
orders. Define L(X) as the maximum two-primary part of the orders
among roots of unity appearing as zeros or poles of odd-indexed
chains T_a with a≤X (use L(X)=1 if this set is empty). It is a power
of two. If the output is bounded, then necessarily
$$
L(X)\ge c\sqrt X/\log X
$$
for an absolute c>0 and all sufficiently large X. This is a
quantitative structural requirement independent of polynomial degree
or the odd-order parts.

Proof: fix a large X and use L=L(X). If L≥√X the conclusion holds.
Otherwise take K=X/(C_0 log(2L)) where C_0 is a sufficiently large fixed
absolute constant, and r=exp(−1/K). Use the odd powers of a primitive
2L-th root. For each odd a≤X the exact norm identity (3) applies, since
its root orders have two-primary parts at most L. Their contribution
to the log primitive norm is
sum_(odd a≤X) log(1+r^(aL)).
For a≤K/L this summand is at least log(1+e^−1), so the sum is at least
c₁ K/L for large X (K/L→∞ under L<√X).

For the remaining a>X we cannot apply (3). But the chain coefficients
are universally dominated by partitions into powers of two, so for
|z|≤1/4 we have |T_a(z)−1|≤C_1|z| with a common absolute constant.
By choosing C_0 large, all tail evaluation points r^a have such small
modulus that log|T_a(r^a ζ^{ua})|≥−2 C_1 r^a, uniformly in the phase.
Summing over L angles and all a>X, the total tail log loss is at most
in magnitude C_2 L K exp(−X/K) = C_2 L K (2L)^(-C_0).
Choose C_0 large enough that this is ≤(c₁/2)K/L for all L≥1.
Thus the full log primitive norm is ≥(c₁/2)K/L.

If the output coefficients were bounded by an absolute B, the full
log norm could be at most L log(B/(1−r))=O(L log X).
Consequently X≲L² log(2L) log X, and as L<√X we conclude
L≳√X/log X. This argument uses only finite exact norms plus a
uniform analytic tail bound, and never assumes equidistribution of
chain types.
