# Temporal Gaussian correlations and typical short suffix suborbits

December 30, 2026. Independently audited ordinary partial result. Suffix cycles, not the full-number conjecture.

Definitions use the preceding general grid-CLT proof (suffix-clt.md). Let g(d)=(9(d mod2)−d)/2, g(x) denote g(floor(10{x})), and G_m(x)=Σ_{i=0}^{m−1}g(10^i x), where fractional parts are implicit. Let Y uniform over y≡1 mod4 mod2^m; let X=Y/2^m, and X_j={5^j X}, the complete suffix orbit. Define signed statistic Z_{m,j}=G_m(X_j).

## Fixed temporal shifts are jointly Gaussian

For any fixed t≥0, g(5^t x) is constant on decimal cylinders of depth t+1 (breakpoints have denominator 10*5^t, which divides 10^(t+1)). Every finite linear combination of these digit observables is therefore a bounded centered function of a fixed number of consecutive decimal digits under Lebesgue measure. Its time sequence under ×10 is finite-dependent.

The preceding conditional grid moment comparison applies verbatim to such an observable: a cluster spanning ℓ now uses at most 10^(ℓ+t_max+1) equal decimal cylinders, just a fixed multiplicative factor larger for fixed time shifts. Its Lebesgue moments are those of the stationary finite-dependent digit process, rather than iid one-digit factors. The normalized sum of a centered bounded finite-dependent stationary process converges in moments to a Gaussian with variance equal to the sum of its lag covariances (the usual finite-dependent CLT; alternatively expand each fixed moment, partition times into clusters of distance at most t_max, discard singleton clusters, and only pair clusters contribute at leading order). The same cutoff and moment-transfer argument as before then gives the Gaussian limits on the full dyadic suffix grid. Cramér–Wold gives joint centered Gaussian limits for any finite fixed shifts j.

## Explicit covariance

Write h(x)={x}−1/2, H_m(x)=Σ_{i<m}h(10^i x).
The elementary digit identity

    g(x)=4 floor(10{x})−9 floor(5{x})
        =9h(5x)−5h(x)−4h(10x)

implies

    G_m(x)=9(H_m(5x)−H_m(x))+4(h(x)−h(10^m x)).

The final term is uniformly bounded, so irrelevant to normalized covariance. For positive integers a,b,

    ∫_0^1 h(ax)h(bx) dx = gcd(a,b)^2/(12ab).

For example, the Fourier coefficients of h at nonzero n are −1/(2π i n); L² Parseval retains exactly the equal frequencies a n=b n', and summing the inverse squares proves the identity.

For fixed t≥0 let C_H(t)=lim_m (1/m)∫_0^1 H_m(5^t x)H_m(x)dx. In the double sum let r=j−i. The gcd²/(ab) factor for a=10^i5^t,b=10^j is
- 5^(−t)10^r if r<0;
- 5^(−t)(5/2)^r if 0≤r≤t;
- 5^t 10^(−r) if r>t.

The factors are summable in r; each pair-offset multiplicity divided by m tends 1. Summing the three geometric series and dividing by12 gives

    C_H(t) = (16·2^(−t)−5·5^(−t))/108.

The centered limiting covariance of G follows from the first-difference identity (bounded remainder contributes o(m) by Cauchy–Schwarz):

    C_G(0) = 162 (C_H(0)−C_H(1)) = 6.
    C_G(t) = 81 (2 C_H(t)−C_H(t−1)−C_H(t+1))
           = −6·2^(−t)+12·5^(−t),   t≥1.

These are also the suffix-grid limiting covariances by the moment comparison. Thus limiting temporal correlations are ρ_t=−2^(−t)+2·5^(−t), strictly negative for all t≥1 and exponentially decaying. Exact cycle diagnostics (source/suffix_lag.py, notes/suffix-lag-probe.log) agree with convergence but are not used in proof. The limiting covariance total is zero, consistent with telescoping digit-sum differences.

## Any growing window of a uniformly chosen starting phase is typical

Set S_{m,j}=1_{Z_{m,j}<0}, μ_m=E S_{m,0}→1/2. Stationarity is exact because ×5 permutes the cycle. For fixed t, the joint Gaussian result, and continuity of its sign distribution (positive variances and |ρ_t|<1), show

    Cov(S_{m,0},S_{m,t}) → (1/(2π)) arcsin(ρ_t), t≥1.

This classical bivariate Gaussian quadrant formula follows, for example, by writing two correlated normals as projections of an isotropic 2D Gaussian and measuring the wedge angle. The limit at lag0 is 1/4. The absolute lag covariance series converges because ρ_t decays geometrically.

For any deterministic weights w_j in [0,1] and fixed block length T, the mean-square of a centered weighted block average is bounded by

    T^(−2) Σ_{i,j<T}|Cov(S_{m,i},S_{m,j})|,

uniformly over weights and start times. For m→∞ its limsup is O(1/T), by stationarity and the summable limiting covariances. Partition any length L(m)→∞ interval into consecutive blocks of length T plus a remainder of <T. By convexity of squared modulus (Jensen), the mean-square of the centered weighted average over all L(m) terms has limsup O(1/T), independently of the weights or rate of growth of L(m). Let T→∞. In particular the negative sign frequency of the full m-digit suffix statistic approaches 1/2 in probability over a uniform initial suffix phase **for every growing time-window length**, even much shorter than the period.

Moreover for any fixed or m-dependent initial phase θ, take weights w_j=1_{frac(θ+jα)≥log10 2}. Irrational rotation is uniformly equidistributed over initial phase θ, hence Σw_j/L(m)→α. Combining with μ_m→1/2 proves

    (1/L(m)) Σ_{j<L(m)} 1_{frac(θ+jα)≥log10 2} S_{m,j}
       → α/2 in probability over uniform initial suffix phase,

uniformly in θ. No assumption of independence of signs along time; the explicit covariance gives block control.

## Precisely why this does not prove A122955

Uniform starting phase is essential. The full power sequence corresponds to a special deterministic start, not a typical random phase. For m large and e in [m, floor(m/α)], 5^e≤10^m (indeed equality never holds), so ALL digits fit within the m-digit suffix and phase is Y=5^(e−m) without wrap. This is the initial segment of the suffix orbit from seed Y=1 before the first modulo wrap. It has length Θ(m), versus full cycle 2^(m−2). To settle A122955 it is necessary and sufficient to prove the α/2 weighted sign density on these initial pre-wrap segments: necessity by subtracting two full density prefixes; sufficiency by partitioning the exponent range into successive geometric shells with ratio approximately α, controlling the leftover initial fraction by α^J and then J→∞. The random-phase theorem removes almost all phases as possible exceptions, but does not exclude seed 1 from a set of vanishing relative density. The missing argument is actual seed-specific arithmetic, not more complete-cycle sampling.

### Cellular-automaton negative result (helper)
Exact LSD-first local rule F(d)_i=5(d_i mod2)+floor(d_(i−1)/2), with inverse d_i=2(d'_(i+1) mod5)+floor(d'_i/5), equivalently multiplication by 2 with decimal shift in reverse time. Global complement 9−d commutes with F and negates g, but maps finite-zero background to finite perturbation of all-nine background; not the positive-power finite seed orbit. The modified complement J(d)=9−d for 1..8, J(0)=0,J(9)=9 still negates g, but fails to commute with F (d_i=1,d_(i−1)=0 gives F=5, JF=4, FJ=0). On a spatially periodic [5,0] word (LSD ordering), F^3 gives [1,3]; G per period changes from2 to7. Repeating [5,0] N times as a finite word yields G(x)+G(125x)=9N+O(1) because F^3 has finite interaction radius. Hence no universal three-step sign-reversal identity with only bounded boundary correction. These failures do not rule out a special property of seed1.

### Stronger counterexample to seed-uniform short-time balance

Take X_N=13(10^(3N)−1)/999, decimal 013 repeated N times (leading zero harmless). On a cyclic 3-digit word, F corresponds exactly to multiply by 5 modulo 999: the wrapped carry counts 10^3 as 1. Starting residue13 yields 36 distinct residues and returns to13. The signed digit statistic per three-digit block is the 12-cycle

    7,−1,4,−7,10,−4,−2,−1,−5,2,1,−4

repeated three times; it sums to zero but has 7 negative and 5 positive values. Exact direct replay in source/periodic_ca.py. For t steps starting at finite X_N, locality of the one-sided radius-one carry rule implies agreement with periodic evolution at every index t≤i≤3N−1. Only O(t) cells can differ at the two boundaries (the finite support grows by at most t). Therefore G(5^t X_N)=N*g_{t mod12}+O(t) with absolute universal constant. For any L(N)→∞ with L=o(N), all the signs on 0≤t<L eventually match the 12-cycle, since every |g_j|≥1. The length-growth condition for multiplying X_N by5 is irrational rotation with some starting phase θ_N. Each fixed t mod12 progression equidistributes uniformly in θ_N as L→∞ (rotation step12α irrational). Thus the length-growth and negative digit-sum-change joint frequency tends exactly 7α/12 rather than α/2 over these varying starting seeds. This refutes seed-uniform short-time sign balance, not the fixed-seed-one conjecture. It also independently refutes a derivation of sign balance from zero mean signed increments.
