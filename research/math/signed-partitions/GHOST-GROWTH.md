# A sub-square-root logarithmic-growth obstruction for arbitrary dyadic chains

This is a necessary condition on the unrestricted sign tables, not
just rational or polynomial chains. For each odd a let T_a(y) be the
dyadic chain, so T_a has constant 1, integral coefficients and
T_a mod 2 = 1+y. Define the integral formal logarithmic-derivative
coefficients b_a(n) by y T_a'(y)/T_a(y)=sum_{n≥1} b_a(n)y^n.

**Theorem.** If the global signed partition product F has uniformly
bounded coefficients, then it is impossible that
$$
\sup_{a\text{ odd}} |b_a(n)|=o(\sqrt n).
$$
In fact one can take the absolute constant c=1/20 such that for infinitely
many n some chain a has |b_a(n)|≥c sqrt(n). This is uniform over all
chains; individual chains could have different bounds. No
rationality, periodicity, or absence of interior zeros is put in the
hypotheses.

## 1. Exact congruence on every dyadic chain

Every integral formal unit has a unique Euler product
T_a(y)=prod_{d≥1}(1-y^d)^{e_{a,d}} with integer exponents, obtained
recursively by the coefficient at each new degree. For odd d, put
E_d=sum_{j≥0} 2^j e_{a,2^j d} in the 2-adic integers. In characteristic
two, (1-y^(2^j d))=(1-y^d)^(2^j). Write E_d in binary digits; the
resulting product of factors (1+y^n) with exponents 0 or 1 is the
unique such binary Euler product in F2[[y]] (compare the first
coefficient at which two choices differ). Since T_a mod2=1+y, its
only nonzero binary Euler bit occurs at n=1. Therefore E_1=1 and
E_d=0 for every odd d>1. This applies without any assumptions on
growth of the Euler exponents (the formal and 2-adic products converge
at every specified degree and bit, respectively).

Taking logarithmic derivatives,
b_a(n)=−sum_{d|n} d e_{a,d}. If n=2^J m with m odd, grouping divisors
by odd part yields
$$
 b_a(2^J m)\equiv-1\pmod{2^{J+1}}.
$$
In particular for every L=2^J and every m≥1, b_a(Lm)≡−1 mod 2L.
This congruence is exact for every row grouping, not a numerical test.

## 2. Deep dyadic resonance

Assume for contradiction that |b_a(n)|≤η sqrt(n) for every odd a
and all n sufficiently large, where η>0 is a small absolute
constant to be specified. For each a, the formal series
log T_a(y)=sum b_a(n)y^n/n then converges in the open disk (its
finitely many initial terms cause no problem). Its exponential equals
T_a by the derivative identity and constant term 1. Thus every chain
is automatically zero-free in the disk; no separate assumption is
needed.

Choose a sufficiently large dyadic L (at least the growth-hypothesis
threshold) and set M=floor(L/(4η²)). For 1≤m≤M, the bound on b_a(Lm)
is at most L/2, and the congruence above forces b_a(Lm)=−1 for
every a. Let ζ have order 2L, and r=exp(−t). Summing the real
logarithms on the primitive dyadic twists indexed by odd u mod 2L,
orthogonality of those roots gives
$$
\sum_{u\text{ odd}}\log|F(r\zeta^u)|
=\sum_{a\text{ odd}}\sum_{m\ge1}
\frac{(-1)^m b_a(Lm)}{m}e^{-aLmt}.
$$
Indeed the sum of ζ^{u an} for odd a vanishes unless n is a multiple
Lm of L, in which case it equals L(-1)^m. Absolute convergence of
the chain logarithms in the sum over a is justified for any fixed
r<1: the large-n coefficients have the common polynomial bound;
the finitely many smaller coefficients are bounded uniformly in a
by the binary-partition coefficient envelope on T_a and formal
inversion. Hence we may interchange the sums.

Compare this expression with the same expression replacing all
b_a(Lm) by −1. That baseline is exactly
sum_(a odd) log(1+exp(−aLt)), which as t tends to 0 grows as
π²/(24Lt), by the odd-spaced Riemann sum with integral π²/12.
In particular it is at least c₀/(Lt) for t sufficiently small
depending on L, for a fixed absolute c₀>0.

All terms m≤M agree with baseline. The absolute error from higher
m is at most
$$
\sum_{m>M}\frac{\eta\sqrt{Lm}+1}{m}
  \sum_{a\text{ odd}} e^{-aLmt}
\le\frac1t\left(
 \frac{\eta}{\sqrt{L}}\sum_{m>M}m^{-3/2}
 +\frac1L\sum_{m>M}m^{-2}
\right).
$$
We used sum_{a≥1}e^(−aLm t)≤1/(Lm t). Integral comparison gives
sum m^(−3/2)≤2/sqrt M and sum m^(−2)≤1/M, so with
M=floor(L/(4η²)) the total error is O(η²/(Lt)), with absolute constant.
For explicit constants, M≥L/(8η²) for sufficiently large L, so the error is ≤14η²/(Lt). Take η=1/20. The baseline is at least π²/(48Lt), for t sufficiently small depending on fixed L, larger than twice this error.
The primitive log sum must then be ≥c₀/(2Lt).

In contrast uniformly bounded coefficients imply |F(rζ^u)|≤C/(1−r)
for every u. The primitive log sum is at most L log(C/(1−r)),
O_L(log(1/t)), a contradiction as t→0 with L fixed.
This proves the theorem and its absolute limsup version.

The growth condition is not known to follow from flatness itself,
and likely cannot be assumed. The conclusion is instead that any
solution must exhibit chain logarithmic complexity on at least the
square-root scale, or have chains with zeros that preclude such a
uniform formal bound in the first place. It extends the cyclotomic
norm obstruction to arbitrary potentially irrational chains.

## Simpler general congruence proof (all primes)

The congruence used above admits a short direct proof avoiding Euler
factorization. More generally if S,T are integral formal units
(constant term 1), and T≡S (mod p) for a prime p, then for each n≥1
their formal logarithmic derivative coefficients satisfy
$$
b_T(n)-b_S(n)\equiv0\pmod{p^{v_p(n)+1}}.
$$
Indeed T/S=1+pU for an integral series U with constant term zero.
In Q[[y]] the formal logarithm gives
$$
b_T(n)-b_S(n)=
\sum_{j=1}^n (-1)^{j+1}p^j\frac{n}{j}[y^n]U^j.
$$
Every term is integral: n[y^n]U^j/j=[y^(n−1)]U' U^(j−1).
Its p-adic valuation is at least v_p(n)+j−v_p(j)≥v_p(n)+1
since j≥1 and j−v_p(j)≥1. Thus every summand has the required
divisibility. Take p=2 and S=1-y for the chain parity condition;
b_S(n)=−1. This also explains the modular ghost congruence on
arbitrary integral power series, independently of rationality.
