# Necessary interaction of the dyadic chains

For a sign table let f_k(y)=1+sum_{m>=1} ε(k,m)y^m. Group factors by
the odd part a of k. Define
T_a(y)=prod_{j>=0} f_{a 2^j}(y^{2^j}), for positive odd a.
Then F(x)=prod_{a odd} T_a(x^a). Products are formally well-defined and
converge locally uniformly in the complex unit disk, since each row is
bounded in absolute coefficient by the geometric series and the sum
of deviations of the factors from 1 converges.

## 1. Individually flat chains cannot be combined

Modulo 2, each f_k(y) equals 1/(1-y). Using the finite binary expansion
identity prod_{j=0}^{J}(1+y^(2^j))=(1-y^(2^(J+1)))/(1-y), we obtain
T_a(y) ≡ 1+y (mod 2) as formal power series. Therefore if all T_a have
coefficients in {-1,0,1}, each T_a is exactly 1±y. In that case at
x=i r, 0<r<1,
|F(ir)|=prod_{a odd} sqrt(1+r^(2a)).
Take K=1/(1-r). For positive odd a≤K, each term of the log of this
product is bounded below by a positive absolute constant for large
K. So log|F(ir)|≥cK. But a flat global output has
|F(ir)|≤sum_n r^n=K. Contradiction.
This argument concerns arbitrary row sign series, not just products of
one-digit binary factors. Any solution must have some nonflat chains.

## 2. Even uniformly bounded-degree polynomial chains are impossible

**Theorem.** No flat global solution can have every T_a a polynomial
with degrees bounded by some fixed D (regardless of the row patterns
or the integer coefficient magnitudes originally allowed).

**Proof.** Assume flat F. The formal and analytic grouping above
allows application of Jensen's inequality to count chain zeros, in
exactly the same spirit as LTS note 1578000 for individual rows: for
fixed 0<ρ<σ<1, let K be a positive integer and R=σ^(1/K). Every odd
a≤K for which T_a has a zero of modulus≤ρ supplies a zeros of F,
counting multiplicity, at modulus≤ρ^(1/a). Its contribution to Jensen's
sum at R is at least log(R^a/ρ)≥log(σ/ρ). The contributions add even
for coinciding zeros; local uniform convergence of the product ensures
that each finite chain product divides F holomorphically. Since F(0)=1
and |F(z)|≤1/(1-R) on |z|=R, the number of such odd a≤K is O(log K).
We may avoid a radius coinciding with a zero or take a radial limit
of Jensen's inequality; the included zeros lie strictly within R.

Now any T_a different from 1±y has a zero of modulus at most
ρ=2^(-1/D) (the case D=0 impossible from parity). Indeed T_a has
constant coefficient 1 and linear odd coefficient. If degree≥2 its
leading integer coefficient is nonzero and even by T_a≡1+y mod2,
hence modulus at least 2; if degree 1 but not 1±y the lead also has
modulus at least 2. The product of the root moduli is at most 1/2.
Thus for each fixed M>1, among odd a≤MK there are at most O_D,M(log K)
exceptional chains not equal to 1±y.

There is also a uniform coefficient bound B depending only on D:
for degrees≤D, every coefficient is bounded in absolute value by
the number of partitions of that degree into powers of two, because
expanding the chain product gives a sum of ±1 signs over exactly
those tuples of multiplicities. Thus |T_a(z)-1|≤B D|z| (for |z|≤1,
taking B≥1 as a common bound). Every exceptional polynomial has degree
≤D and nonzero integer lead, so can be factored T_a(z)=L_a prod_j
(z-α_j) with |L_a|≥1; there are at most D roots counted with multiplicity.

Let r range over J_K=[1-2/K,1-1/K] for K large. On this interval all
good chains contribute nonnegative log modulus at x=i r, and those
with odd a≤K contribute at least c>0 each (c is absolute). There are
K/2+O(1)-O(log K) good such chains. Thus their total log contribution
is ≥c'K for large K, uniformly in r.

We next bound the average negative contributions of the exceptional
polynomials with a≤MK, where M will be a sufficiently large fixed
constant. For odd a and any complex root α, write β=i^{-a}α and
u=Re β. On J_K the function g(r)=r^a is strictly increasing with
g'(r)=a r^(a-1)≥e^{-4M} for large K (using a≤MK). If u lies in
g(J_K), choose r₀ with g(r₀)=u; if not, choose the closer endpoint in
the monotone range. Then |(ir)^a-α|=|g(r)-β|≥|g(r)-u|
≥e^{-4M}|r-r₀|. Averaging log over J_K (length 1/K), we have
K integral_{J_K} log|r-r₀| dr ≥ -log K-1-log 2, for any r₀ in the
interval. Hence each root contributes an average ≥-log K-4M-1-log 2.
The lead contributes ≥0. The exceptional chains with a≤MK therefore
contribute at worst -O_{D,M}((log K)^2) on average, not a linear loss.
Singularities at individual real radii are integrable.

Finally for a>MK, |(ir)^a|≤e^{-a/K}. Choose M sufficiently large
(in terms of B,D) that BD e^{-M}≤1/2. Then
log|T_a((ir)^a)|≥-2BD e^{-a/K}. Summing over odd a>MK gives a uniform
lower bound -O(BD K e^{-M}). Choose M still larger so this loss is at
most c'K/2. The locally uniform analytic product gives the sum of
logs away from zeros; the tail has an absolutely uniformly convergent
log bound on the r interval. Overall the average log|F(ir)| on J_K
is at least c'K/2-O_{D,M}((log K)^2), growing linearly. But flat F
would have log|F(ir)|≤log K pointwise. Contradiction.

This theorem rules out all sign constructions in which each dyadic
chain simplifies to a polynomial of uniformly bounded degree, not
only chain-flat or binary-digit constructions. It does not rule out
unbounded-degree or genuinely infinite chains, nor solve Newman.

## 3. (Stronger) Polynomial-chain degrees must grow at least square-root scale

The uniform-degree assumption can be relaxed substantially. If all the
odd-indexed chain series T_a are polynomials and their global product
F has flat coefficients, let D(X) be the maximum degree over odd a≤X.
Then there exists an absolute c>0 such that, for all sufficiently large X,
$$
D(X)\ge c\sqrt{X}/\log X.
$$
Consequently even an unbounded-degree family with
D(X)=O(X^θ) for any fixed θ<1/2 is impossible.

**Proof.** For a large integer K take the same radial interval
[1-2/K,1-1/K]. The previous tail estimate can be made **independent of
all chain degrees**: for |z|≤1/4,
|T_a(z)-1|≤prod_j (1-|z|^(2^j))^(-1)-1 ≤ C|z|,
with an absolute C (take logs and use -log(1-u)≤2u for u≤1/4).
Thus after a>MK, for a sufficiently large absolute fixed M, the entire
tail has log modulus lower bound -C' K exp(-M), at most c'K/4 in
absolute magnitude as in section 2.

Set D_K=D(MK)≥1. Every chain a≤MK different from 1±y has a zero of
modulus ≤ exp(-log 2 / D_K). At the radius
R=exp(-log 2/(2 MK D_K)),
each such chain contributes ≥log 2/(2D_K) to Jensen's sum for F.
Hence the number of exceptional chains a≤MK is bounded by
O(D_K log(K D_K)), since flatness bounds the entire Jensen sum by
log(1/(1-R)) = O(log(K D_K)). The factorization/averaging argument
in section 2 gives their combined average log contribution at least
-O_M(D_K² log K log(K D_K)), with no coefficient bound needed.

If D_K≥K, the claimed lower bound already holds. Otherwise
log(K D_K)≤2log K. There are ≥K/2-O(1)-O(D_K log K) good chains
with odd a≤K. Each contributes at least an absolute c₀>0 uniformly
on the interval. Combining good, exceptional and tail contributions
gives, for absolute positive c₁,C₁,
$$
\frac{1}{|J_K|}\int_{J_K}\log |F(ir)|\,dr
\ge c_1K-C_1D_K^2(\log K)^2.
$$
Here the O(D_K log K) loss in the count of good chains has been
absorbed in the displayed quadratic error, and positive good
contributions outside a≤K ignored. Flatness bounds the left hand
side by log K. Hence D_K²(log K)²≥c₂K for all sufficiently large K.
Taking X arbitrary large and K=floor(X/M), monotonicity of D gives
the claimed lower bound.

This is an all-order necessary growth condition on polynomial dyadic
chains. It is not a proof that the full signed-partition conjecture
fails: some T_a could already have genuinely infinite support, and
very rapidly growing polynomial degrees are not excluded.
