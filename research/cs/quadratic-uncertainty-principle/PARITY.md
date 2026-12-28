# Integer divisibility and a small Pfaffian obstruction

These notes concern exact real linear combinations of quadratic Boolean phases representing the indicator \(\delta_0\) of zero in \(\mathbb F_2^n\). They complement the published superlinear lower bound reviewed in PRIOR-BOUND.md, but do not prove a new asymptotic rank bound.

## 1. Integer formulation and a general degree-divisibility bound

Suppose \(\delta_0\) belongs to the real span of \(r\) phases \((-1)^{q_i}\). The evaluation matrix has integer entries \(\pm1\), and the right-hand side is integral. Rational row reduction therefore gives rational coefficients as well. Clearing denominators and dividing by a common gcd gives a primitive integer relation

\[
\sum_{i=1}^r A_i(-1)^{q_i(x)}=D\delta_0(x),\qquad
D>0,\qquad \gcd(D,A_1,\ldots,A_r)=1.
\tag{1}
\]

Absorb constant terms of \(q_i\) into the signs of \(A_i\), so \(q_i(0)=0\).

More generally, suppose the Boolean polynomials \(q_i\) have degree at most \(d\geq1\). Their signs, expressed as real multilinear polynomials on the Boolean cube, are products

\[
(-1)^{q_i(x)}=\prod_{S\in\mathcal M_i}(1-2x_S),
\qquad x_S=\prod_{j\in S}x_j,\quad |S|\leq d,
\]

where \(\mathcal M_i\) is the set of nonconstant monomials in the binary algebraic normal form of \(q_i\). Multiplication here is in the Boolean real algebra (so \(x_j^2=x_j\)). Any contribution to the coefficient of \(x_U\), for \(U\neq\varnothing\), must select a family of monomials with union \(U\). At least \(\lceil |U|/d\rceil\) monomials are required to cover \(U\), so that coefficient is divisible by \(2^{\lceil |U|/d\rceil}\).

On the right of (1), \(\delta_0=\prod_{j=1}^n(1-x_j)\), whose coefficient of \(x_U\) is \((-1)^{|U|}\). Taking \(U=[n]\) proves

\[
2^{\lceil n/d\rceil}\mid D.
\]

Also \(\sum_i A_i=D\) by evaluating (1) at zero. Consequently

\[
\sum_i |A_i|\geq D\geq 2^{\lceil n/d\rceil}.
\]

This is a lower bound on the **integer coefficient weight**, not on the number of nonzero real coefficients: without a bound on their magnitudes, it does not imply an exponential rank bound.

For \(d=2\), \(n\geq3\), the denominator is divisible by \(4\). Reducing (1) modulo \(4\), using \((-1)^{q_i}=1-2q_i\), shows that the XOR of the Boolean polynomials with odd \(A_i\) is identically zero. The number of odd \(A_i\) is even and nonzero, by evaluation at zero and primitivity. If two such coefficients were the only odd ones, their normalized polynomials would coincide; this is excluded by a representation with distinct phases. Thus at least four odd indices are necessary in that case.

## 2. Pfaffian coordinates at the smallest possible 2-adic denominator

From now on let \(n=2m\) be even and \(d=2\). The polar alternating matrix \(B_i\) of \(q_i\) over \(\mathbb F_2\) has off-diagonal entries the coefficients of the quadratic monomials \(x_jx_k\) in its algebraic normal form.

For any \(2k\)-element subset \(U\subseteq[n]\), the coefficient of \(x_U\) in the sign polynomial, divided by \(2^k\) and reduced modulo \(2\), is

\[
\operatorname{Pf}(B_i[U])\in\mathbb F_2.
\tag{2}
\]

Indeed, choosing more than \(k\) ANF monomials yields a multiple of \(2^{k+1}\), and choosing fewer cannot cover \(U\). Choosing exactly \(k\) monomials that cover \(2k\) points means choosing a perfect matching of distinct quadratic monomials on \(U\); their sum modulo two is the Pfaffian. The sign \((-1)^k\) disappears modulo two. Linear ANF terms cannot appear in such a minimal cover.

Make the additional assumption \(v_2(D)=m\), the smallest valuation allowed by the general divisibility bound. Let \(I=\{i:A_i\ \text{odd}\}\). From (1) and (2),

\[
\sum_{i\in I}\operatorname{Pf}(B_i[U])
=\begin{cases}
0,& |U|=2k,\ k<m,\\
1,& U=[n].
\end{cases}
\tag{3}
\]

The \(U=\varnothing\) identity is just the even parity of \(|I|\). In the exterior algebra on \(\mathbb F_2^n\), write \(B_i\) also for the two-form represented by its entries, and define

\[
E(B)=\sum_{U\subseteq[n],\ |U|\text{ even}}\operatorname{Pf}(B[U])\,e_U,
\]

where \(e_U\) is the exterior basis monomial on \(U\), and the empty Pfaffian is one. Then (3) is exactly

\[
\sum_{i\in I}E(B_i)=e_{[n]}.
\tag{4}
\]

Two identities we use are

\[
E(A+B)=E(A)E(B),\qquad E(A)^2=1.
\]

For the first, expand

\[
E(B)=\prod_{j<k}(1+B_{jk}e_je_k).
\]

Nonzero monomials are precisely disjoint matching products, and multiplication of two factors with the same pair adds their coefficients since \((e_je_k)^2=0\). The identities follow. These divided Pfaffian powers are also equivariant under linear changes of basis: one may verify this by lifting the two-form and the change-of-basis variables to characteristic zero, where the coefficient of each degree \(2k\) in the exponential is the \(k\)-th exterior power divided by \(k!\). Both this divided-power expression and its coordinate transform have the integral Pfaffian matching formulas, so their polynomial identity reduces modulo two. Equivalently, this is the standard change-of-basis identity for exterior divided powers of a two-form.

Note the scope of (4): if \(v_2(D)>m\), its right side becomes zero instead. We cannot assume the smallest possible valuation for a general representation.

## 3. Four odd coefficients cannot attain the minimal denominator for \(n\geq6\)

**Proposition.** If \(n=2m\geq6\) and (1) has \(v_2(D)=m\), then at least six of the primitive coefficients \(A_i\) are odd.

**Proof.** The empty and degree-two components of (4) imply that the number of odd indices is even, and that \(\sum_{i\in I}B_i=0\). A set of only two odd indices would therefore have equal polar two-forms, making their two \(E(B_i)\) cancel completely, contradicting (4).

Suppose exactly four indices are odd. Multiply (4) by \(E(B_1)\); this does not change the right-hand side because \(E(B_1)\) has constant coefficient one and all its other terms wedge to zero with the top monomial. Using \(\sum B_i=0\) and the multiplicative identity for \(E\), the left-hand side becomes

\[
1+E(A)+E(B)+E(A+B)=(1+E(A))(1+E(B)),
\]

for suitable two-forms \(A,B\). Since \(n\geq6\), the degree-four component must vanish, giving \(A\wedge B=0\).

We claim that for any binary two-forms with \(A\wedge B=0\),

\[
(1+E(A))(1+E(B))=0.
\tag{5}
\]

Put \(A\) in the usual alternating normal form under a linear change of basis,

\[
A=\sum_{j=1}^{\rho} e_{2j-1}e_{2j},
\]

where \(2\rho\) is its rank. Equivariance of the divided Pfaffian powers justifies this coordinate choice.

- If \(\rho=0\), the claim is immediate.
- If \(\rho\geq3\), any basis monomial \(e_pe_q\) of \(B\) which is not one of the complete selected pairs uses at most two selected pairs. Choose an unused selected pair; the coefficient of the four-element monomial obtained by adjoining it to \(e_pe_q\) in \(A\wedge B\) is exactly the coefficient of \(e_pe_q\) in \(B\), since no other complete selected pair lies in that four-element set. Hence this coefficient is zero. Thus \(B\) is a sum of selected pairs. The coefficient of the union of two different selected pairs in \(A\wedge B\) forces their coefficients in \(B\) to agree. Therefore \(B=0\) or \(B=A\). In either case (5) follows from \(E(A)^2=1\).
- If \(\rho=2\), any monomial of \(B\) using a coordinate outside the four-dimensional support of \(A\) has an unused selected pair, so the same coefficient argument forces it absent. Both \(A\) and \(B\) are supported on that four-dimensional space. The product in (5) has minimum degree four, whose component is \(A\wedge B=0\), and no higher degree can occur there.
- If \(\rho=1\), every nonzero monomial of \(B\) must meet the single selected pair of \(A\), since a disjoint monomial would produce a unique nonzero coefficient in \(A\wedge B\). Every positive-degree monomial in \(E(B)\) is a product of such monomials, so wedging it with \(A\) gives zero. As \(1+E(A)=A\), (5) follows.

Thus with four odd indices the left side of (4), after multiplication by \(E(B_1)\), is zero, contrary to the nonzero top monomial. This excludes four odd coefficients and proves the proposition. \(\square\)

This is only a small structural obstruction in the lowest-denominator case. It gives no unbounded or superlinear rank lower bound by itself. In the higher-denominator case the Pfaffian identity has zero on the right, and small exact dependencies can occur; the above argument then yields no such contradiction.


## 4. Sharp equal-integer-weight bound, arbitrary degree

If every coefficient \(A_i\) has absolute value at most \(W\), then
\(rW\ge2^{\lceil n/d\rceil}\). For \(W=1\) this is exactly sharp: partition
the variables into \(k=\lceil n/d\rceil\) blocks of size at most \(d\),
and express AND as the product over blocks of
\((1-(-1)^{\prod_{j\in B}x_j})/2\).
Expanding the product gives \(2^k\) degree-\(d\) phases, each with
coefficient \(\pm2^{-k}\). Translation gives the corresponding formula
for \(\delta_0\). Neither construction nor lower bound establishes
optimality when coefficients have freely varying magnitudes.

The kernel-checked file lean/PhaseDivisibility.lean proves the
divisibility and bounded-integer-coefficient bound on finite Boolean
cubes for all \(d\ge1\), using the subset expansion of monomial signs.
Its explicit exponent hypothesis \(k=0\) or \(d(k-1)<n\) permits
\(k=\lceil n/d\rceil\). Ordinary equivalence to Boolean polynomial
algebraic normal forms is explained above; this is not the exact
unrestricted LTS target.
