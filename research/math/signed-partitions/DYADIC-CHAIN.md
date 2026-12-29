# Structural obstructions from separating the odd part of a partition size

These are ordinary all-degree obstructions, not a resolution of
Newman's unrestricted signed-partition conjecture. They do not rely on
periodic assignments of rows or on a search over finite prefixes.

Write
\[
 F(x)=\prod_{k\ge1}F_k(x^k),\qquad
 F_k(y)=1+\sum_{m\ge1}\varepsilon_{k,m}y^m,\quad
 \varepsilon_{k,m}\in\{-1,1\}.
\]
The output and each factor are holomorphic for \(|x|<1\). The product
converges locally uniformly since, for fixed \(0<r<1\),
\(\sum_k r^k/(1-r^k)<\infty\). Group its rows by odd part \(a\):
\[
 T_a(y)=\prod_{j\ge0}F_{a2^j}(y^{2^j}),\qquad
 F(x)=\prod_{a\ {\rm odd}}T_a(x^a).
\]
The regrouping is valid both formally and by locally uniform
convergence. Crucially, every chain has the same parity series:
\[
 \overline{T_a}(y)
   =\prod_{j\ge0}(1-y^{2^j})^{-1}
   =1+y \quad\hbox{in }\mathbb F_2[[y]].
 \tag{1}
\]
For instance the finite product through \(j=J\) is
\((1-y)^{-(2^{J+1}-1)}=(1-y)/(1-y^{2^{J+1}})\) in characteristic
two, giving (1) in the formal limit. Also \(T_a(0)=1\) and
\(T_a'(0)=s_a\in\{-1,1\}\) exactly.

## 1. Independent flat-chain construction is impossible

If every chain \(T_a\) itself has coefficients in \(\{-1,0,1\}\),
then (1) forces \(T_a(y)=1+s_a y\). For \(x=ir\), \(0<r<1\),
\[
 |F(ir)|=\prod_{a\ {\rm odd}}|1+s_a i^a r^a|
   =\prod_{a\ {\rm odd}}(1+r^{2a})^{1/2}.
\]
The expression grows exponentially in \(1/(1-r)\), regardless of
the choices of \(s_a\). Indeed taking \(r=e^{-1/K}\) and the odd
\(a\le K\) already gives \(\log|F(ir)|=\Omega(K)\).

Uniformly bounded output coefficients would give
\(|F(x)|\le C/(1-|x|)\), a contradiction. Thus a successful signing
cannot obtain its flat output by first balancing all dyadic chains
independently, even when the sign rows *within* each chain are wholly
unrestricted.

## 2. Cyclotomic rational chain obstruction

**Theorem.** Suppose every \(T_a\) is a finite product of normalized
cyclotomic polynomials to integer powers (a rational function with
constant term one, whose finite zeros and poles are roots of unity).
Suppose there is a common bound \(2^J\) on the two-primary part of the
order of every root or pole of every \(T_a\).
Then the output \(F\) cannot have uniformly bounded coefficients.

This permits arbitrarily large odd parts of the root orders and
arbitrary, even non-equidistributed, choices of chain types.

**Proof.** Write the normalized cyclotomic polynomial with order \(d\)
as \(\Phi_d^*(y)\), with constant term one; in particular
\(\Phi_1^*(y)=1-y\). Factor each chain as
\[
 T_a(y)=\prod_{d\ {\rm odd}}\prod_{j=0}^J
   \Phi_{2^j d}^*(y)^{e_a(j,d)}
\]
with finitely many nonzero integer exponents for each \(a\).
Modulo two, for odd \(d\),
\[
 \overline{\Phi_{2^j d}^*}
   =(\overline{\Phi_d^*})^{\varphi(2^j)}
 \quad (\varphi(1)=1).
\]
The reductions of the cyclotomic polynomials of distinct odd orders
have pairwise disjoint root sets over \(\overline{\mathbb F}_2\):
their roots have the corresponding exact multiplicative orders, since
the order is coprime to the characteristic. Hence (1), as an identity
of rational functions over \(\mathbb F_2\), implies the *integer*
exponent identities
\[
 E_a(d):=\sum_{j=0}^J\varphi(2^j)e_a(j,d)
   =\begin{cases}1&d=1,\\0&d>1.\end{cases}       \tag{2}
\]
Negative exponents are allowed here: unique valuations at the distinct
sets of roots establish (2) for rational functions as well as
polynomials. There is no modulo-two reduction of the exponents themselves.

Put \(L=2^J\), let \(\zeta\) be a primitive \(2L\)-th root of unity,
and take the product over odd \(u\bmod 2L\). For any individual
linear root factor,
\[
 \prod_{u\ {\rm odd}\bmod 2L}(1-\alpha y\zeta^u)
    =1+\alpha^L y^L .
\]
Here the primitive \(2L\)-th roots are exactly the roots of
\(z^L+1\). As \(\alpha\) ranges over primitive \(2^j d\)-th roots,
\(\alpha^L\) ranges over primitive \(d\)-th roots with multiplicity
\(\varphi(2^j)\), because \(d\) is odd and \(j\le J\).
Therefore (2) gives the exact norm identity
\[
 \prod_{u\ {\rm odd}\bmod 2L}T_a(y\zeta^u)=1+y^L.
 \tag{3}
\]
This calculation works for every chain, without a shared finite library
or any density assumption.

Since \(a\) is odd, multiplication by \(a\bmod 2L\) permutes the
odd residue classes. Substitute \(y=r^a\) in (3), multiply over odd
\(a\), and use locally uniform product convergence:
\[
 \prod_{u\ {\rm odd}\bmod 2L} F(r\zeta^u)
     =\prod_{a\ {\rm odd}}(1+r^{aL}).
 \tag{4}
\]
The right side is positive and has logarithm \(\Omega_L(1/(1-r))\).
If the output coefficients were uniformly bounded, the left side
would have modulus at most \((C/(1-r))^L\), whose logarithm is only
\(O_L(\log(1/(1-r)))\). Contradiction.

## 3. Finite library of arbitrary rational chain outputs is impossible

**Theorem.** Suppose the dyadic chains \(T_a\) are rational functions
belonging to any fixed finite library (the assignments may be arbitrary).
Then \(F\) cannot have uniformly bounded coefficients.

This includes the uniformly bounded-degree polynomial-chain case,
because each coefficient of a given finite degree depends on only
finitely many row signs, so there are only finitely many such
polynomial outputs.

First we justify the needed denominator property. A rational series
with integer coefficients and constant term one has a representation
\(P/Q\) with integral polynomials and \(P(0)=Q(0)=1\). One elementary
proof uses the finite-dimensional rational span of its sequence of
coefficients and all its forward shifts (including finitely many
initial terms before an eventual recurrence). Its intersection with
integer sequences embeds in a finite-rank lattice by evaluation at
finitely many coordinates that separate this span. It is a finitely
generated free abelian group invariant under the shift, whose
characteristic polynomial therefore gives a monic integer recurrence
on the coefficients. The associated denominator has constant term one.
Reducing the numerator and denominator by their common factors using
Gauss's lemma preserves integral coefficients and constant terms one.

Because the chain \(T_a\) is holomorphic on the open unit disk,
the reduced \(Q\) has no roots inside. Its constant term is one and
its leading coefficient a nonzero integer, so the product of its
root moduli is at most one. Hence all roots have modulus exactly one,
the leading coefficient has modulus one, and Kronecker's theorem
implies all its roots are roots of unity. If \(T_a\) is zero-free on
the disk, the identical argument applies to \(P\).
Thus every zero-free chain in the finite rational library satisfies
the hypotheses of Section 2 with a common \(J\). Call the other chains
exceptional. As the library is finite, all exceptional types have
some zero of modulus at most a fixed \(\rho<1\).

Assume the output is uniformly bounded by \(C\) in coefficient magnitude.
The Jensen/Blaschke argument from LTS note #1578000 applies also to
these chain factors: for any fixed \(\rho<\sigma<1\) and integer \(K\),
each exceptional odd \(a\le K\) supplies \(a\) zeros of \(F\) coming
from \(T_a(x^a)\) (counting multiplicity). Divide out their Blaschke
factors on the circle \(R=\sigma^{1/K}\); the quotient has the same
boundary mean-square norm, whose upper bound is \(C^2/(1-R^2)\).
At the origin each exceptional chain contributes a multiplicative
factor at least \((\sigma/\rho)^2\) to the squared modulus of the
quotient. Therefore the count \(E(K)\) of exceptional chains through
\(K\) obeys
\[
 (\sigma/\rho)^{2E(K)}\le C^2 K/(1-\sigma),
 \qquad E(K)=O(\log K).
 \tag{5}
\]
Local uniform product convergence guarantees divisibility and
additivity of multiplicities even when these zeros coincide.

For the same fixed \(L\) as in Section 2, let
\[
 R_a(y)=
 \frac{\prod_{u\ {\rm odd}\bmod 2L}T_a(y\zeta^u)}
      {1+y^L}.
\]
By (3), \(R_a=1\) for every nonexceptional chain. The exceptional
\(R_a\)'s belong to a finite rational library, are holomorphic in the
disk, and have constant term one. We claim that there exist
\(t_K\in[1/K,2/K]\) for which
\[
 \sum_{a\ {\rm exceptional}}\log|R_a(e^{-a t_K})|
    \ \ge -O((\log K)^2).
 \tag{6}
\]

To see this, choose a large fixed \(B\) such that, uniformly over the
finite library, \(|R_a(y)-1|\le B_0|y|\le1/2\) for \(0\le y\le e^{-B}\).
There are \(O(\log K)\) exceptional \(a\le BK\), by (5).
Their evaluation arguments \(y=e^{-at}\), \(t\in[1/K,2/K]\),
lie in \([e^{-2B},1]\). The only possible zeros of a fixed rational
numerator that come arbitrarily close are positive real zeros.
For each such zero \(0<\lambda<1\) and each exceptional \(a\le BK\),
exclude the interval
\[
 \left|t-\frac{-\log\lambda}{a}\right|<K^{-2}.
\]
There are \(O(\log K)\) such intervals because the library is finite,
and their total length is \(O(\log K/K^2)<1/K\). Choose \(t_K\) outside
them. The mean value theorem bounds
\[
 |e^{-a t_K}-\lambda|
  \ge \min(e^{-2B},\lambda)K^{-2},
\]
since \(a\ge1\). For a positive root of modulus at least one the
distance is \(\ge1-e^{-1/K}\gg1/K\); all other roots have fixed
positive distance from the real evaluation segment. Constant term
one excludes a zero at the origin. Factoring the finitely many
numerators and bounding the finitely many denominators above on
the unit disk now gives a uniform bound
\(|R_a(e^{-a t_K})|\ge c K^{-C_1}\). This costs only \(O((\log K)^2)\)
in total logarithm for the exceptional \(a\le BK\).

For the tail \(a>BK\), the bound near zero gives
\(\log|R_a(e^{-a t_K})|\ge-O(e^{-a/K})\).
The number of exceptional \(a\) in
\([2^j BK,2^{j+1}BK]\) is \(O(\log K+j+1)\) by (5), so summing the
exponentially decaying bound over these dyadic intervals costs
only \(O(\log K)\). This proves (6).

At \(r=e^{-t_K}\) the analogue of (4) becomes
\[
 \prod_{u\ {\rm odd}\bmod 2L}|F(r\zeta^u)|
   =\prod_{a\ {\rm odd}}(1+r^{aL})\,
     \prod_{a\ {\rm exceptional}}|R_a(r^a)|.
\]
The baseline product's logarithm is \(\Omega(K)\) (use odd \(a\le K\)
and \(t_K\le2/K\)); by (6), the exceptional product loses at most
\(O((\log K)^2)\). This contradicts the logarithmic upper bound
\(O_L(\log K)\) from bounded output coefficients, proving the theorem.

## 4. Separate obstruction to linear dyadic Mahler equations

By Euler's pentagonal theorem, the reciprocal of the unrestricted
partition generating function modulo two is the generalized pentagonal
indicator series \(A(x)\). Its two-kernel is infinite: \(A_{2^k n}=1\)
for positive \(n\) exactly when \(24\cdot2^k n+1=t^2\) for a positive
integer \(t>1\). Then \(t^2\equiv1\bmod 2^{k+3}\), whence
\(t\equiv\pm1\bmod 2^{k+2}\) and
\[
 n\ge\frac{(2^{k+2}-1)^2-1}{24\cdot2^k}\longrightarrow\infty.
\]
Each such subsequence has a positive support entry, for example take
\(t=1+3\cdot2^{k+3}\). Thus their first positive support indices are
unbounded but finite, giving infinitely many distinct kernel sequences.
By Christol's theorem \(A(x)\) is transcendental over \(\mathbb F_2(x)\),
as is its reciprocal \(\overline F(x)\). Nonautomaticity of partition
parity is also known in the literature (see *Automatic sequences and
parity of partition functions*, 2025).

Consequently no signed-partition output, whether flat or not, can satisfy
a nontrivial linear dyadic Mahler equation
\[
 \sum_{j=0}^m A_j(x)F(x^{2^j})=0,\qquad A_j(x)\in\mathbb Q(x).
\]
Clear rational-function denominators and integer denominators, divide
all remaining polynomial coefficients by their largest common power
of two, and reduce modulo two. Since
\(\overline F(x^{2^j})=\overline F(x)^{2^j}\) in characteristic two,
the result is a nonzero polynomial relation over \(\mathbb F_2(x)\),
impossible by transcendence. This excludes any construction that yields
such an output functional equation, but not every nonperiodic or
algorithmic sign table.

## Scope

These chain arguments leave open the original unrestricted sign tables:
a chain may be irrational, or the rational types may be infinite with
unbounded dyadic root orders or uncontrolled exceptional types.
Even a successful chain-wise construction with unbounded complexity
would still have to show coefficient cancellation across distinct odd
chains. No novelty priority claim or external submission is made.
