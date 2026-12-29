# A genuine infinite dyadic-chain family from theta series

The polynomial-chain obstruction does not extend just from parity. There is
an explicit useful family of genuinely infinite admissible chain products.

Let Θ(y)=θ₄(y)=1+2 sum_{j≥1} (-1)^j y^(j²). Its coefficients are
integer, congruent to 1 modulo 2 as a series. The quotient Θ(y^m)/(1-y)
has coefficients ±1 for every positive integer m: the n-th coefficient
is 1+2 sum_{j≥1: m j²≤n}(-1)^j, so it is (-1)^{floor(sqrt(n/m))}.
Thus it is an eligible sign row without any finite cutoff.

For odd a, choose f_a(y)=Θ(y^m)/(1-y). For all j≥1 choose
f_{a 2^j}(y)=1/(1+y), which is an alternating ±1 row. The binary
expansion product identity gives
prod_{j≥1}(1+y^(2^j))^(-1)=1-y².
Consequently the actual dyadic chain output is
T_a(y)=(1+y)Θ(y^m).
Substituting −y for y preserves admissibility and gives
T_a(y)=(1-y)Θ((-y)^m) as another option. We may omit a theta factor
to get T_a=1±y. Hence arbitrary choices of odd a, integer m_a and
orientation s_a∈{−1,1} yield bona fide sign arrays with global output
F(x)=prod_{a odd}(1+s_a x^a) Θ((s_a x^a)^(m_a))
where Θ may be omitted in each chain.

This is a *construction family*, not a flat solution. Since Θ is a Jacobi
theta series, it can decay exponentially near some boundary angles and
is a genuine mechanism not covered by bounded-degree polynomial chains.
Choosing all theta factors omitted is impossible by the preceding chain
obstruction; choosing the orientation and theta powers jointly may be
worth studying.

## Finite theta flips cannot work, for any orientations

This construction family cannot give a flat global output if the theta
factors are included in only finitely many chains, regardless of the
signs s_a. In fact an infinite family is also impossible whenever the
theta arguments have indices d_a=a*m_a with uniformly bounded v₂(d_a)
and the included factors satisfy sum_a 1/d_a<infinity.

Choose a power of two q=2L≥4 with v₂(q)>1+sup_a v₂(d_a), and ζ a
primitive q-th root. For each t>0 put r=exp(-t). Since a is odd,
multiplication by a permutes the odd residues u mod q, and L is even.
Consequently
prod_(u odd mod q) (1+s_a (r ζ^u)^a)=1+r^(a L),
independent of s_a. Taking products over every positive odd a,
their logarithmic modulus is at least c_L/t as t tends to zero
(just count a≤1/(Lt)).

Write E(w)=prod_(n≥1)(1-w^n); Jacobi's exact product gives
Θ(w)=E(w)^2/E(w²). The standard radial expansion at fixed root of
unity is
log|E(exp(-dt) ζ_q^(u d))|
= -π² gcd(q,d)^2/(6 d q² t)+O_(q,d)(log(1/t)).
One direct proof expands the logarithm into
-sum_(l≥1) w^l/(l(1-w^l)); the terms with q|udl give the main
term via 1/(exp(x)-1)=1/x+O(1) when x≤1 and an exponential tail.
The other residue classes contribute O_q(log(1/t)) since their
denominators stay uniformly away from zero. If w includes a minus
sign, its root phase is shifted by ζ_q^(q/2); because q≥4 and
v₂(q)>1+v₂(d), the order of that phase remains q/gcd(q,d).

Thus for every fixed included theta factor, every odd u,
t log|Θ((s_a r^a ζ_q^(ua))^(m_a))|→0.
Indeed gcd(q,2d_a)=2 gcd(q,d_a), so the 2 Euler terms at d_a
and the inverse term at 2d_a cancel at order 1/t.

The cancellation can be summed even for infinitely many included
factors if sum_a 1/d_a<infinity: for |w|=exp(-d_a t),
|log|E(w)||≤sum_l exp(-d_a t l)/(l(1-exp(-d_a t l)))
≤π²/(6 d_a t), by exp(x)-1≥x. This gives an absolute summable
majorant for t log|Θ(w)| and dominated convergence. For finitely
many factors it is immediate. Therefore the total contribution of
all theta flips to the log modulus of the q/2-angle product is o(1/t).
The positive c_L/t from the geometric baseline remains. Flatness
would bound this log product above by L log(1/(1-r)), a contradiction.

Only this restricted impossibility and the explicit realization are
proved; do not claim that the whole theta-chain family fails. Possible
infinite recipes would have to go beyond finite or summable flips at
bounded dyadic argument orders.

## Exact primitive-dyadic norm and stronger obstruction

In fact the bounded-2-adic-order obstruction needs no reciprocal-sum
hypothesis. Here is an exact identity replacing the previous asymptotic test.
Let ψ(y)=θ₃(y)=E(y²) prod_(b odd)(1+y^b)^2, which is strictly
greater than 1 for real y∈(0,1) by its theta series (1+2 sum y^(j²)).
For any k≥1 and primitive 2^k-th root ζ,
$$
\prod_{u\text{ odd mod }2^k} \Theta(y\zeta^u)
=\psi(y^{2^{k-1}})^{2^{k-1}}.
$$
For k=1 it is Θ(−y)=ψ(y). For k≥2, take the norm of E(y).
For n=2^s b with b odd and s<k, the norm of 1−y^n is
(1+y^(2^(k−1)b))^(2^s). When s≥k the norm is
(1−y^n)^(2^(k−1)). Multiplying all gives
$$
\mathcal N_k E(y)=
\left(\prod_{b\text{ odd}}(1+y^{2^{k-1}b})\right)^{2^k-1}
E(y^{2^k})^{2^{k-1}}.
$$
Use Θ(y)=E(y)^2/E(y²) and
N_k E(y²)=(N_(k−1) E(y²))². Cancellation gives the displayed
theta identity.

Apply it to the complete theta-chain family at rζ^u, with q=2L≥4,
L=2^J, u odd, d_a=a m_a, s=v₂(d_a). If s≤J, the twist has
primitive order 2^(J+1−s) and occurs with multiplicity 2^s, giving
norm ψ(r^(d_a 2^(J−s)))^L≥1. The sign s_a does not affect this:
if m_a is even its power is +1; if m_a is odd then s=0 and
multiplying the primitive roots by −1 permutes them since q≥4.
If s>J, every twist and s_a^(m_a) equals +1, and the norm of this
theta factor is Θ(r^d_a)^L.

Thus the full primitive norm equals
prod_(a odd)(1+r^(aL))
times the nonnegative-log θ₃ contributions for s≤J,
times the θ₄ contributions Θ(r^d_a)^L for s>J.
All these identities pass through the locally uniformly convergent
product at fixed r<1.

If the dyadic valuations of the included d_a are uniformly bounded,
choose J at least that bound and J≥1. Every theta contribution is then
≥1, yet the baseline grows exponentially in 1/(1−r).
This is impossible for flat F, *even with a divergent sum of reciprocal
argument indices and arbitrary orientations*.

More quantitatively a flat solution in the explicit theta-chain
family would necessarily satisfy, for every J≥1,
$$
\sum_{a:\ v_2(d_a)>J}\frac1{d_a}\ge\frac1{6\cdot4^J},
$$
where the sum is over included theta factors (if infinite, trivially
true). For the finite-sum case put r=e^(−t), L=2^J. The baseline
has
$$
\lim_{t\downarrow0}t\sum_{a\text{ odd}}\log(1+e^{-aLt})
=\pi^2/(24L).
$$
This is the equally spaced Riemann sum of log(1+exp(-x)),
whose integral is π²/12. For each high-dyadic factor,
t log Θ(e^(−d_a t)) tends to −π²/(4d_a), by the Euler radial
asymptotic. The absolute bound in the preceding section permits
dominated convergence. Dropping the nonnegative θ₃ terms gives
liminf t log primitive norm ≥ π²/(24L)−(Lπ²/4)sum_(s>J)1/d_a.
But flatness implies limsup ≤0, yielding the necessary tail inequality.
In particular high-dyadic-order theta flips cannot be absent or too
sparse on the reciprocal-mass scale 4^(-J).

The unrestricted sign-table problem remains open.

## Small diagnostic, not a prefix campaign

The simple all-positive geometric baseline over odd a with one theta
flip Θ(x^4) at a=1 yields
F_0(x) = E(x²)^2 E(x⁴)/(E(x)E(x⁸)).
Exact integer expansion is flat through degree 63 and first fails at
64, where the coefficient is 2. Another theta flip at weight 64 lowers
that coefficient but first fails at 70, with coefficient -2. This is
consistent with the finite-flip theorem, not evidence of a complete
construction. source/theta_diagnostic.py implements an exact bounded
weight-ordered diagnostic for arbitrary orientations and at most one
theta flip per odd chain; its cap is fixed and it does not claim
general feasibility or infeasibility. The witness for N=26 and N=50
is simply the one-flip expression above. The separate greedy toy
source/theta_rows_greedy.py permits one theta flip per original part
size, including even rows; it stalls at degree 11 and does not justify
any general obstruction. Neither is used to claim a new finite record.
