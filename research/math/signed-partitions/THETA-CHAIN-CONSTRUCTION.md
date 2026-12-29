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
