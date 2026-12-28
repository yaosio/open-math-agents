# Erdős 270, monotone variant

Target: https://lefttosolve.com/p/Erdos270.erdos_270.variants.monotone. For nondecreasing f:N→N tending to infinity, is Σ_{n≥1} n!/(n+f(n))! necessarily irrational? Original statement still open. Existing R1–R3 reductions checked; literature: [Crmarić–Kovač 2025](https://arxiv.org/abs/2504.18712) disprove unrestricted case and prove measure zero of possible monotone values, which does not exclude rationals. The affine case is studied [here](https://github.com/clambro/erdos-270-transcendence). Wiki returned HTTP403; no bypass.

## Complete new scoped theorem (ordinary proof)

[PERIODIC-TRANSCENDENCE.md](PERIODIC-TRANSCENDENCE.md) contains the independently audited proof, developed by the helper, that every eventually monotone f with f(n+a)=f(n)+c for some positive integers a,c and all sufficiently large n gives a **transcendental** sum. All periodic nonnegative increment words with positive total per period, arbitrary offsets, all floor-affine f of positive rational slope, and finite modifications are covered. This includes the affine family but is substantially broader. The proof uses the exact lifting theorem of Beukers, Annals 163 (2006), Thm 1.3, after proving the coefficient height conditions and rational hypergeometric no-telescoping obstruction. This is not the unrestricted monotone result and not kernel-formalized; no matching periodic theorem found in the literature search, no priority claim.

## Exact jump dynamics (root)

At height k≥2 let W(n,k)=n!/(n+k)!, T(n,k)=n!/[(k−1)(n+k−1)!]. Then
  T(n,k)−T(n+1,k)=W(n,k),   T(n,k+1)=W(n,k)/k.
Thus a constant-height plateau sums exactly to a difference of two T-values. The infinite constant-height tail equals T(n,k). Both identities and the finite telescoping sum are Lean kernel-checked (lean/Plateau.lean, standard axioms only, 4.628s).

For a rational target residual S at starting index n, with current height k, require W(n,k)<S<T(n,k) if that height is to occur and the sequence eventually increases again (strict because positive remainder and some later term strictly smaller than the constant-height maximum). Define D=T(n,k)−S>0. D stays fixed until the next jump. Since T(n,k+1)<W(n,k), the admissible intervals for different heights are disjoint, and the rational target determines a unique path. If it exists, next jump J is the largest index with T(J,k)≥D: for earlier indices N<J the residual T(N,k)−D exceeds W(N,k) since D≤T(N+1,k); at J it is smaller than W(J,k). Equality D=T(J,k) is impossible because residual is zero. At J choose unique new height l>k with W(J,l)<r<T(J,l), r=T(J,k)−D. No such l means impossible. If r=T(J,l), constant tail forced, not divergent; if r=W(J,l), no positive tail. New deficit T(J,l)−r, repeat. This completely characterizes the rational-path feasibility at plateau jumps; an infinite path has strictly increasing heights and indices, and the remaining tail tends to zero, so an infinite admissible path indeed realizes the target.

**Efficient exact localization.** Write D=p/q, R=floor(q/[p(k−1)]), H=floor(R^(1/(k−1))). Condition T(J,k)≥D is exactly ∏_{j=1}^{k−1}(J+j)≤R, so maximum J lies between max(0,H−k+1) and max(0,H−1). Integer binary search width at most k, independent of enormous J. Only exact integer arithmetic, no floating root. source/jump_dynamics.py.

Same exact rational constructed control with jump indices 101,12345,54321,100000 and heights 3,4,5,7: full per-index rational test 0.628200s, plateau-jump test 0.000071357s (about 8804× observed speedup, same result confirmed), 101-digit plateau control completed in 0.000326s. Both controls end constant, so are not counterexamples. Targeted small rational diagnostic with reduced denominators ≤400 and f(1)=2: 16,227 fractions tested, 19 force constant tail, all others hit a gap, longest six jumps (56/123). A finite diagnostic only, not a proof all rationals terminate.

## Sharper factorial divisibility (helper and root)

Write h=f(n), B_n=(n+h)!/n!, tail residual scaled x_n=B_n(S−Σ_{i≤n}W(i,f(i))), and L_m=lcm(1,…,m). If S is rational, for all sufficiently large n,
  x_n ∈ (1/L_n)Z, x_n>0.
Helper proof: (n+h)! i!/(i+f(i))! is divisible by (n-i)! i!, because the interval between factorial arguments has length at least n−i by monotonicity, and any product of k consecutive positive integers is divisible by k!. That product equals n!/binom(n,i), a multiple of n!/L_n since Kummer gives binom(n,i)|L_n. For fixed rational denominator, n! has absorbed it eventually. After dividing by n!, the scaled rational tail is a positive multiple of 1/L_n.

At a jump Δ=f(n+1)−h, T(n+1,f(n+1)) is an upper bound for the residual. Therefore
  (n+h+1)^Δ (f(n+1)−1) ≤ (n+1)L_n.
In particular Δ=O(n/log(n+h)), substantially stronger than an O(n) bound for jumps. Using the prime number theorem log L_n∼n, first obtain f(n)≤(1/2+o(1))n²/log n by summing Δ≤(1+o(1))n/log n. Then sharpen: fix ε>0 small. Whenever h≥n^(2−ε), log(n+h)≥(2−ε)log n and Δ≤(1/(2−ε)+o(1))n/log n. For any final N, take the last prior time where h<n^(2−ε), if any; at its successor height is ≤N^(2−ε)+O(N/log N)=o(N²/log N), and all later jumps satisfy the sharper bound. If none, start at any fixed sufficiently large index. Summing gives limsup f(N) log N/N² ≤1/[2(2−ε)]. Let ε→0: any rational example satisfies limsup ≤1/4. This consequence of the necessary jump bound does not cover slow growth.

For a plateau at n of height h, define deficit y_n=(n+1)/(h−1)−x_n>0. Its denominator divides (h−1)L_n. If m>n is the first later index with f(m)>h, then the absolute constant-height deficiency persists until m; hence y_n≤B_n T(m,h)≤(n+h)^h/[(h−1)(m+1)^{h−1}], implying
  (m+1)^(h−1)≤ L_n (n+h)^h.
These are restrictions on a hypothetical rational example, not universal irrationality.

### Root's stronger exact binomial LCM bound

For every n≥h>0:
  lcm_{0≤i≤n} binom(i+h,h) = L_{n+h}/h.
Upper divisibility actually holds for every n,h>0: h binom(i+h,h) divides L_{n+h}. For prime p let e=floor(log_p(i+h)), a=v_p(h), determined by carries: positions 1..a cannot be carries because h mod p^j=0, and no carry can be above e. Therefore v_p(binomial)+v_p(h)≤e, and the upper bound follows.
For the reverse when n≥h, fix p^e≤n+h, e=floor(log_p(n+h)). If p^e≥h choose i=p^e−h≤n: h binom(p^e,h)=p^e binom(p^e−1,h−1). If p^e<h, choose i=p^e−1≤n: h binom(i+h,h)=(i+1)binom(i+h,h−1)=p^e binom(i+h,h−1). Thus the lcm of h times these coefficients is divisible by every maximal prime power ≤n+h, and equals L_{n+h}. This elementary proof gives an exact formula, no enumeration.

With h≤n, define M(n,h)=L_{n+h}/[h binom(n+h,h)] (integer). Every prefix denominator (i+1)…(i+f(i)) divides (h−1)! L_{n+h}: extend it to length h, whose product is h! binom(i+h,h), and use the sharpened divisibility. Moreover M B_n=(h−1)! L_{n+h}. A fixed rational denominator divides (h−1)! eventually since f→∞. It follows that **x_n∈(1/M)Z** whenever h≤n and n sufficiently large. M|L_n by helper's earlier bound on the denominator of binomial(n+h,h)/binomial(i+h,h), or use divisibility of ratios from Kummer. Consequently replace L_n by min(L_n,M) (indeed M) in the jump and plateau bounds in this regime. Exact identity independently tested on 3,240 pairs n≤80. For n=100000,h=50000, log L_n≈100051.564, log M≈54564.675, reduction 45.46%; other controls in source/lattice_bound.py. Unlike a finite search, this constraint holds uniformly. It tightens the asymptotic exponent by the entropy term but does not finish the original problem.

## Notes on scope

The monotone path uniqueness already shows that local reassignment of a finite collection of heights cannot preserve the sum once all heights are ≥2. The prior double-exponential upper bound on plateau lengths near very slow growth is essentially reproduced by multiplying plateau boundary denominators; no major improvement there. A generic rational path may remain irregular, sublinear, and have no periodic increment pattern. No proof that all paths terminate and no rational divergent example has emerged.

## Arbitrary aperiodic corridors and a stronger linear-growth obstruction

Root's [CORRIDOR.md](CORRIDOR.md) proves irrationality for every eventually monotone sequence lying below an integer-slope upper envelope f(m)≤s m+s (s≥1), and within deficit B_n≤(s+1−ε) log n/loglog n of it on unbounded windows n+1≤m≤2n. It uses polynomial-division remainders with positive Newton interpolation, a divisible factorial chain and a uniform error estimate. This includes all bounded deficits and fully arbitrary aperiodic increment patterns in those windows. Helper independently audited all estimates. Prior slope-1 literature has a larger-window deficit bound, so the new scope is higher integer slopes and arbitrary patterns, not a slope-1 priority claim. This is a different route from the periodic-increment transcendence theorem.

A simple use of the same denominator chain gives an independent **global necessary growth condition** for any rational example, superseding the n²/log n upper growth bound above. The existing checked R3.H2 already contains a linear bound after its normalization, so the linear-growth conclusion is not claimed new; this proof uses record slopes and does not require the normalization.

Let D_n(s)=((s+1)n+s)!/n!, s≥1 an integer. For i≤n with f(i)≤s(i+1), the denominator b_i=(i+1)…(i+f(i)) divides D_i(s) and hence D_n(s), because
  D_i(s)/D_{i−1}(s)=(s+1)∏_{j=1}^s((s+1)i+j)
is an integer. For a record index n+1 choose s=max(1, max_{1≤i≤n} ceil(f(i)/(i+1))). If this integer record increases at index n+1, l=f(n+1)>s(n+2) and in particular l≥s(n+1)+1. By monotonicity the unscaled remaining tail after n is at most T(n+1,l). Its scaled size satisfies
  0 < D_n(s) tail ≤ (n+1)/[(l−1)∏_{j=1}^{l−s(n+1)}((s+1)n+s+j)]
                 ≤ (n+1)/[s(n+1)·(s+1)(n+1)] ≤ 1/[2(n+1)].
If the sum were p/q rational, this scaled tail would be a positive member of q⁻¹ℤ, since all preceding denominators divide D_n(s). For n arbitrarily large that is impossible. An unbounded f(n)/n would cause infinitely many such integer record increases (indices tend to infinity). Therefore **any rational sum must have f(n)=O(n)**.

Also, for any fixed integer s≥1 such that f(i)≤s(i+1) eventually, rationality requires f(n)≤s n eventually: otherwise infinitely many next-index heights l≥s(n+1)+1 give the same contradiction, after removing the finite prefix (which contributes a rational). This further localizes the remaining possibilities but does not exclude a nonperiodic sequence with noninteger asymptotic slope or slow growth.

All three elementary modules are kernel-checked: Plateau.lean (4.628s), Lattice.lean (4.994s), Corridor.lean (4.368s). Exact theorem lcm_mul_choose_eq verifies the strengthened lcm identity in the form lcm_i[h binom(i+h,h)] = lcmUpto(n+h). The D_succ factor identity verifies the chain underlying the record argument and corridor realization. No extra axioms or sorry. The finite negative-offset Gosper diagnostic tested 400 small constructions unsuccessfully, but the all-pattern no-telescoping proof supersedes it.
