# An aperiodic integer-slope corridor theorem for Erdős 270

This ordinary proof complements the periodic-increment transcendence theorem. It covers many entirely aperiodic monotone sequences, but requires a quantitative corridor near an integer slope. It does not solve the unrestricted monotone conjecture. Prior work for slope 1 includes [the small-deficit result](https://aixiv.online/abs/2612.00805) and a [larger-window bound](https://aixiv.online/abs/2612.00826); we do not claim a better slope-1 record or priority.

**Theorem.** Fix an integer s≥1. Suppose f is eventually nondecreasing, f(n)≤s n+s eventually, and for an unbounded sequence of integers n the entire window n+1≤m≤2n satisfies
```
s m+s−f(m) ≤ B_n,
B_n ≤ (s+1−ε) log n / log log n
```
for some fixed ε>0 and all sufficiently large n in that sequence. Then S(f)=Σ m!/(m+f(m))! is irrational. In particular bounded deficits under the upper corridor suffice, and the increment pattern need not be periodic. The lower window condition implies f tends to infinity under monotonicity.

## 1. A divisible denominator chain

Let
```
D_n = ((s+1)n+s)! / n!.
```
This is an integer and D_n/D_(n−1)=(s+1)∏_{r=1}^s((s+1)n+r) is an integer for n≥1. The term m!/(m+f(m))! for any m with f(m)≤s m+s is an integer multiple of 1/D_m. Discard finitely many terms to arrange the upper corridor and monotonicity. If S(f) were rational, the scaled remaining tail
```
R_n = D_n Σ_{j≥1} (n+j)!/(n+j+f(n+j))!
```
would lie in q⁻¹ℤ for a fixed integer q>0, because D_m|D_n for every m≤n. We will express R_n as a lattice-valued polynomial part plus a strictly positive vanishing error.

## 2. Rational functions with nonnegative proper remainders

Write b=f(n+j)−s(n+j) and ℓ=(s+1)j+b−s. The j-th scaled tail term equals
```
(n+1)_j / ((s+1)n+s+1)_ℓ
```
if ℓ≥0, where (x)_k is a rising factorial. For negative ℓ the denominator is absent and the term instead has the corresponding product of −ℓ consecutive integer linear factors in the numerator; it is a polynomial. Put X=(s+1)n. Each such polynomial has coefficients with denominators dividing (s+1)^j as a polynomial in X.

For ℓ>0 the term equals (s+1)^(-j) F(X)/G(X), with F the product of X+(s+1)r for 1≤r≤j and G the product of X+s+l for 1≤l≤ℓ. Cancel common factors. Since b≤s, the last denominator offset is (s+1)j+b < (s+1)(j+1). Every uncanceled numerator factor X+A has A strictly larger than every denominator offset, because the denominator includes every earlier positive multiple of s+1 up to its last offset. This observation is independent of monotonicity.

If the reduced G has positive degree v and deg F=u≥v, divide by the monic G:
```
F = Q G + E, degree E < v.
```
Both Q and E have integer coefficients. The remainder E interpolates F at the distinct real roots −B_i of G. On their convex hull all factors of F are strictly positive. Every derivative of F up to order u there is nonnegative (a sum of products of positive factors). Therefore the Newton divided differences of F at the ordered interpolation nodes are nonnegative, and the first one is strictly positive. For X≥0 every Newton basis factor is nonnegative. It follows that E(X)>0. (If G=1 the proper remainder is zero; if deg F<deg G the polynomial part is zero and the original rational function is positive.)

Thus each scaled term can be split into a polynomial in X with coefficients in (s+1)^(-j)ℤ plus a **nonnegative** proper rational remainder. All sufficiently far future terms are proper positive functions at the chosen window; positivity prevents cancellation of the error.

## 3. Uniform bounds for a growing deficit window

Along a subsequence satisfying the window hypothesis let B=ceil(B_n)≥0 and choose
```
J = ceil((B+s+2)/s)+1 = O(B+1).
```
For n large, J<n. For each j<J apply the division above. The sum of polynomial parts evaluated at X=(s+1)n lies in (s+1)^(-J)ℤ. We now bound the errors, uniformly in the permitted choices of b.

For all these terms, canceled factors have offsets bounded in absolute value by C_s(J+1). In the proper case, numerator degree < denominator degree, so the term is O(1/n) when J²/n→0, by bounding the numerator factors by X+C_s(J+1), the denominator factors below by X, and noting (1+C_s(J+1)/X)^J is bounded.

In the case u≥v≥1, the original denominator length ℓ must be ≥2 (length 1 cancels the factor n+1 and leaves a polynomial), so u−v=j−ℓ≤j−2. Also ℓ≥(s+1)j−B, since b≥s−B. Thus
```
u−v+1 ≤ min(j−1, B−s j+1) ≤ B/(s+1)+1.
```
The latter follows by intersecting the two affine bounds, or checking j≤B/(s+1) and j>B/(s+1).

Set H=C_s(J+1)≥1 large enough to dominate all offsets. In Newton's interpolation expression for E, the coefficient of the order-r Newton term is at most binom(u,r)H^(u-r), by the derivative bound on the node interval. For X≥2H, each Newton product is at most (X+H)^r, and G(X)≥X^v. Consequently
```
0 < E(X)/G(X)
 ≤ Σ_{r=0}^{v−1} binom(u,r)H^(u-r) (X+H)^r / X^v
 ≤ 4^J (J+1) H^(u-v+1)/X.
```
For the last estimate use H/X≤1, r≤v−1, u≤J, and (1+H/X)^r≤2^J. Therefore all the proper remainders for j<J, multiplied by (s+1)^J and summed, are bounded by
```
 exp(O_s(J+1)) (J+1)^{B/(s+1)+1} / n.
```
Since J=O_s(B+1) and B≤(s+1−ε)log n/log log n, this tends to zero: its logarithm is at most (1−ε/(s+1)+o(1))log n−log n.

## 4. The far tail

For J≤j≤n, compare with the fixed worst lower-height function g(m)=s m+s−B. Its first scaled term at m=n+J has numerator degree j and denominator length ℓ≥(s+1)j−B; by the choice of J, the denominator length exceeds the numerator length by at least two. Its value is O(1/n²), uniformly as J²/n→0. Successive comparison terms have ratio
```
(m+1)/[((s+1)m+s−B+1)⋯((s+1)m+2s−B+1)]
```
(with s+1 factors), at most 1/2 for sufficiently large n, because B=o(n). Thus the scaled tail over this middle range is O(1/n²).

For m>2n, monotonicity gives f(m)≥f(2n)≥2sn+s−B. Using the exact constant-height tail formula T(2n+1,f(2n)) gives an upper bound. Since D_n≤(((s+1)n+s))^{s n+s}, while the constant-height tail at 2n+1 contains at least 2sn−B−1 factors each ≥2n, its scaled size is exp(−s n log n+O_s(n)+O(B log n)). Both the middle and far tails remain o(1) after multiplying by (s+1)^J. They are strictly positive.

Thus R_n is a sum of a member of (s+1)^(-J)ℤ and a strictly positive error tending to zero even after multiplication by (s+1)^J. But R_n∈q⁻¹ℤ under rationality; multiplying the difference by q(s+1)^J gives a strictly positive integer tending to zero, impossible. This proves the theorem. 
