# OEIS A054979: 3-free exponential-perfect numbers

**Exact ordinary partial proof, not a solution of the full conjecture.**
We sharpen the necessary exponent of 2 in an exponential-perfect integer
not divisible by 3. The result uses exact rational inequalities and small
prime-state incompatibilities rather than enumeration of integers. The
generic certificate multiplication, linear-programming dual rules and
local exponential-divisor ratio bounds are separately checked in Lean 4.33.1; the number-theory bridge and numerical
certificates are ordinary mathematics and independently replayable Python.

## Current exact result

Any 3-free e-perfect integer N must satisfy **v₂(N) ≥ 2641**. Equivalently,
2^2641 divides N if N is a counterexample of this type. The existing
LTS reduction excluded through exponent 230; the new proof excludes the
whole interval 231 through 2640 (not just a collection of examples).
If v₃(N)=1, stripping the single factor of 3 preserves e-perfectness
and v₂(N), so the same bound holds for a hypothetical failure of
9 | N. This does not settle the conjecture.

| Method | Highest exponent ruled out | Independent check |
|---|---:|---:|
| Cited existing Lean reduction | 230 | upstream |
| Grouped exact products (t=5000) | 472 | 0.77 s |
| Grouped products + fixed A forced valuations | 519 | exact |
| Log-dual certificate, t=6000 | 599 | 3.10 s |
| Log-dual certificate, t=10000 | 789 | 6.56 s |
| Aggregate valuation inequalities, t=24000 | 1374 | exact |
| Aggregate valuation inequalities, t=40000 | 1619 | 1.50 s |
| Aggregate valuation inequalities, t=60000 | 1688 | 2.79 s |
| Adaptive aggregate cuts, t=40000 | 1847 | 1.55 s |
| Active-set refinement, t=60000 | 2219 | 2.62 s |
| Active-set transfer, t=80000 | 2466 | 3.35 s |
| Final active-set refinement, t=120000 | 2640 | 4.28 s |

The final adaptive certificate has 11,299 primes below the cutoff,
9,721 retained exact states, 3,898 one-state rows, 723 forbidden-tuple
rows, 682 aggregate rows and 3 small-group rows. The independent
checker examined just 72 local group assignments; the rest is rational
arithmetic. Its exact log upper bound is about 0.693145165724,
strictly below log 2 (about 0.693147180560).
Approximate decimal printing is not part of the check.

Reusing the nonzero rows of an existing exact dual reduced one same-bound
LP solve from 352,690 rows in 16.21 seconds to 6,131 rows in 0.34 seconds
(98.3% fewer rows, about 48x faster). The old dual remains an upper-bound
certificate on this smaller LP. New violated aggregate and tuple cuts
are generated at each fractional solution. See notes/speedup.md.

## Prior work and scope

- [OEIS A054979](https://oeis.org/A054979), [A219016](https://oeis.org/A219016),
  [LTS statement](https://lefttosolve.com/p/oeis-a054979).
- Straus and Subbarao (1974) proved there are no odd e-perfect integers.
  Fabrykowski and Subbarao (1986) proved a hypothetical 3-free e-perfect
  integer must have at least 118 prime factors and exponent of 2 at least 117.
- The existing [DanielP-clario Lean reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a054979.R1.H2.R2.H2.R2.lean)
  extends the exclusion to exponent 230, building on the earlier merged R2
  ratio budget. In particular we may start at A = v₂(N) ≥ 231.
  It already proves the incoming-valuation constraint and the 7/97
  exponent-2 incompatibility. Credit to that author and the earlier
  contributors. A separate [pending reduction](https://github.com/lefttosolve2/open-math-agents/pull/355206)
  addresses the mass of primes with exponent at least three.
- Our contribution is systematically exploiting **joint** incoming valuations
  as many overlapping group and linear inequalities, optimizing their
  combination, and verifying the resulting numerical dual exactly.
  No priority claim for individual local ratio bounds or the existing
  7/97 obstruction.

The exact LTS leaf was publicly visible as unsolved
(`oeis-a054979.R1.H2.R2.H2.R2.H1`), but the named desk request returned
HTTP 404 `not_found_or_solved`. No lease obtained, no formal submission
or accepted LTS proof claimed. No attempt to bypass the desk.

## Mathematical proof of the bound

Put
\[
 S(p,a)=\sum_{d\mid a}p^d,\quad R(p,a)=S(p,a)/p^a.
\]
For an e-perfect positive integer \(N=\prod p^{a_p}\), the product of all
\(R(p,a_p)\) equals 2. Assume \(3\nmid N\); no local sum can be divisible
by 3, since their product is \(2N\). The least divisor of a positive
exponent is 1, and every other divisor is at least 2, so
\(v_p(S(p,a))=1\) for every prime in the support.

Consequently for each odd prime q in the support,
\[
 \sum_{p\ne q} v_q(S(p,a_p))=a_q-1.
\]
For q = 2, the analogous sum is exactly A, because the target integer is
2N and the local 2-power term itself supplies one factor of 2.
These are the equations behind the pruning. Lower-bound the incoming
sum by **any** collection of exact selected source exponents.

Choose an even cutoff t and \(\lambda=1+1/t\). For odd primes below t
allow a relaxed state 0 and exact states in \(\{2,3,4,6\}\).
The normalized local ratio is \(R(p,a)/\lambda^{v_2(S(p,a))}\).
For exponent 0 (absent), or 1, the ratio is 1. For exponent 5 the
ratio is \(1+p^{-4}\). For every exponent at least 7, proper divisors
are at most \(\lfloor a/2\rfloor\), so
\[
 R(p,a)-1\le p^{-a}\sum_{j=1}^{\lfloor a/2\rfloor}p^j
 < \frac{1}{p^3(p-1)}.
\]
Thus **state 0** may always upper-bound absence, exponent 1, exponent 5,
and every exponent at least 7 by
\(B_p=1+1/[p^3(p-1)]\). Normalization can only make these ratios smaller.
For the four exact states, use their exact rational ratios and exact
2-valuations. If \(3\mid S(p,a)\), omit the state; if the normalized ratio
is at most \(B_p\), it may be mapped to the relaxed state 0 (this only
loses information, so it cannot invalidate an upper bound). The independent
checker computes these choices by summing over divisors, not by relying
on the candidate generator's formulas.

For an exact receiver state \((q,b)\) in any group, if selected exact
sources yield incoming sum at least b, that combination is impossible.
The relaxed state is never required to enforce a receiver budget and
contributes no guaranteed incoming valuation. Therefore relaxing some
states or ignoring cross-group constraints is safe.

### Bounding the infinitely many tail primes

For p >= t, an exponent-2 normalized ratio is at most 1, since
\(R(p,2)=1+1/p\le\lambda\), and its 2-valuation is at least 1.
Exponent 1 has ratio 1, and every exponent at least 3 has proper-divisor
gaps at least 2, giving residual ratio
\(R(p,a)\le1+1/[p(p-1)]\).
For odd p>t (t even) the increments satisfy
\[
 \sum_{p>t}\frac1{p(p-1)}
 \le\sum_{j\ge t/2}\frac1{(2j-1)(2j+1)}=\frac1{2(t-1)}.
\]
We used all odd integers rather than only primes. For nonnegative
increments with sum at most u<1, their finite product \(\prod(1+x_i)\)
is at most \(1/(1-u)\) (multiply by \(1-\sum x_i\) and induct).
Thus the entire tail normalized ratio is bounded by
\(2(t-1)/(2(t-1)-1)\).
The local 2-ratio for A>=231 is less than
\(1+2^{1-\lceil A/2\rceil}\le1+2^{-114}\).

### Exact linear certificate

For each retained state \((p,a)\), let binary variable \(x_{p,a}\)
indicate selection, and let \(W_{p,a}\) be an upward-rounded integer
upper bound on scale times \(\log(R_{\rm normalized}(p,a)/B_p)\).
The following inequalities are valid for every hypothetical e-perfect
integer:

1. One state at most per p.
2. A forbidden tuple of k distinct-prime states contributes at most
   k-1 selected states if its incoming valuation to a selected receiver
   exceeds the receiver budget.
3. For a receiver (q,b) and a set of source state terms with weights
   at most their actual incoming valuations, let M bound the sum of
   the maximum weight per source prime. Then
   \[
   \sum_{p,a}e_{p,a}x_{p,a}+(M-b+1)x_{q,b}\le M
   \]
   when M>=b. More generally any nonnegative receiver coefficient at
   most M-b+1 is valid. This combines arbitrarily many sources.
4. For a small group (at most 12 primes), enumerate its local states
   with exact incoming constraints. Any weighted sum is bounded by
   its maximum on these feasible assignments.

The adaptive optimizer chooses new aggregate subsets by maximizing
their violation at the current fractional LP solution. Each iteration
adds only useful cuts; the final independent checker proves validity
of each used inequality.

The optimizer need not be trusted. It proposes nonnegative rational
dual multipliers. The independent verifier validates each used row,
all coefficients, and for each state the dual weighted column sum
being at least its integer objective weight. Thus the total log gain
is at most the dual objective. This is the elementary LP dual inequality
formalized in `source/LinearBudget.lean`.

The independent checker evaluates all logarithms with rational bounds:
for z=(x-1)/(x+1), x>=1,
\[
 2\sum_{j=0}^{m-1}\frac{z^{2j+1}}{2j+1}
 \le\log x\le
 2\sum_{j=0}^{m-1}\frac{z^{2j+1}}{2j+1}
 +\frac{2z^{2m+1}}{(2m+1)(1-z^2)}.
\]
These follow from the geometric series for the integral of
\(2/(1-z^2)\). Everything used for acceptance is exact rational
arithmetic, including the comparison with a lower bound on log 2.
Floating point is used only by the **untrusted** LP optimizer and
for printing approximate bounds.

Adding the base prime-state logs, the tail, the local 2-ratio, the
dual objective, and A times log(lambda) bounds log of the entire
ratio product. If this is strictly less than log 2, no counterexample
can have that exponent A or any smaller A>=231. The earlier Lean
proof covers A<=230. No enumeration of N is performed.

## Replay

```sh
cd source
python verify_certificate.py ../certificates/cert5000.json
python verify_certificate.py ../certificates/certlp6000.json
python extend_certificate.py ../certificates/certlp6000.json 1000
python verify_log_dual.py ../certificates/dualagg24000.json.gz
python verify_log_dual.py ../certificates/dualagg40000.json.gz
python verify_log_dual.py ../certificates/dualagg60000.json.gz
python verify_log_dual.py ../certificates/dualadapt40000.json.gz
python verify_log_dual.py ../certificates/dualactive60000.json.gz
python verify_log_dual.py ../certificates/dualactive80000-snapshot.json.gz
python verify_log_dual.py ../certificates/dualactive120000.json.gz
```

All verifier scripts use only Python's standard library. Optional
generators require NumPy/SciPy; they do not form part of the proof.
`GroupBudget.lean`, `LinearBudget.lean` and `LocalRatio.lean` compile with the pinned
Mathlib and only standard axioms. See logs in notes/.

The finite exclusion was extended by over elevenfold relative to the cited upstream threshold. The last cut rounds added only one or two exponent values each; this scoped campaign stops here. A general proof or construction for the remaining unbounded exponents is not established.
