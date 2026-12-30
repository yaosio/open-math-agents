# A global central limit theorem for the full suffix orbit of powers of five

December 30, 2026. This is an ordinary mathematical proof of a new partial route, independently developed with a helper and checked by the main researcher. It is **not** a proof of OEIS A122955, and no claim of literature priority is made. The wider full-number limit is explicitly left open.

## 1. General grid model

Let integers b≥2, A≥1 satisfy gcd(A,b)=1, put B=Ab, and fix an integer a≥0 and a residue r modulo b^a. For m>a, choose Y uniformly from {0≤y<b^m : y≡r (mod b^a)}. Write X=Y/b^m with m base-B digits, padded by zeroes and using the terminating expansion. This expansion terminates because B^m is divisible by b^m. Let f:{0,...,B−1}→R be bounded and centered, (1/B)Σf(d)=0, with variance σ²=(1/B)Σf(d)^2. If σ²>0, then

    m^(−1/2) Σ_{i=0}^{m−1} f(d_i) => N(0,σ²).

In particular this is not merely convergence of finitely many digit frequencies: the statistic uses the entire m-digit expansion of the random rational. By Cramér–Wold it also gives joint Gaussian limits for any finite collection of centered digit weights (e.g. all digit histogram counts), with the iid uniform-digit covariance matrix.

### Exact conditional arithmetic

Let Y_i=A^i Y mod b^(m−i) be the canonical residue, X_i=Y_i/b^(m−i), d_i=floor(B X_i). Since frac(B X_i)=X_(i+1), these are precisely the digits. For i≤m−a, Y_i is uniform on its congruence class A^i r modulo b^a, because multiplication by A^i is invertible modulo b^(m−i). Thus X_i is a translated finite grid of mesh b^(−(m−i−a)) in [0,1). For i<j≤m−a, conditional on Y_j, the residue Y_i mod b^(m−j) is uniquely fixed by the inverse of A^(j−i). Every one of its b^(j−i) lifts modulo b^(m−i) is equally likely and lies in the required class mod b^a. Hence conditional X_i is a translated grid of mesh b^(−(j−i)). All digit factors at times ≥j are functions of Y_j.

On any equal-width partition of [0,1) into H intervals, the expected value of a bounded step function F on a complete translated grid of mesh η differs from its Lebesgue integral by at most 2||F||∞ H η: each cylinder point count differs from its grid-size-times-length by at most two. The factor 2 is conservative, including endpoints.

### Fixed moments via separated clusters

Fix a positive integer t to be the desired moment order, R=2t and K=2R+4. Let L=ceil(log_b m) and let c be an integer strictly greater than log_b A, e.g. c=ceil(log_b A)+1. Define

    D = ceil(K (c+1)^(R+1) L) + a + 4.

For large m, D<m. Retain positions 0,...,m−D−1. For each product of s≤R digit factors (repetition of times allowed), sort the distinct time indices into consecutive clusters. Start each cluster span ℓ=0; extend it across the next gap g precisely when g≤cℓ+K L. Otherwise start a new cluster. Upon merging, the span is at most (c+1)ℓ+K L. Inductively every cluster span ≤K L((c+1)^R−1)/c. This is O_R(log m).

For the cluster starting at i with span ℓ, its product F(X_i) is constant on B^(ℓ+1) base-B cylinders, bounded by M^R where M=max(1,max_d|f(d)|). If the following cluster begins at j=i+ℓ+g, the conditional error when averaging this product given Y_j is at most

    2M^R B^(ℓ+1) b^(−ℓ−g)
      = 2M^R B A^ℓ b^(−g)
      ≤ 2M^R B b^(−K L),

because g>cℓ+K L. For the last cluster the unconditional mesh b^(−(m−i−a)) obeys the same estimate: m−i−a ≥ D+ℓ+1−a, and D−a≥cℓ+K L by the displayed span bound. Integrals of F with respect to Lebesgue measure are exactly the iid uniform digit product moments, including repeated factors, because Lebesgue base-B digits are iid uniform. All later factors are functions of the state at the start of the next cluster. Iterating conditional expectation, the product moment differs from its iid analogue by at most O_R(m^−K), uniformly in the tuple (constants depend on b,A,f,R, not m or indices).

Expand the s-th moment of the normalized retained sum W_m=m^(−1/2)Σ_{i<m−D}f(d_i). Its difference from the iid analogue is O_R(m^(s/2−K))→0, since there are at most m^s tuples. The iid centered sum of m−D∼m bounded variables has Gaussian normalized moments. This shows convergence for s≤2t. In particular the 2t-th moments of W_m are uniformly bounded. The discarded terms have deterministic magnitude at most M D/√m→0, so binomial expansion and Hölder transfer the t-th moment convergence to the entire normalized m-digit sum. This for every t, followed by the standard Gaussian moment-determinacy theorem, proves the asserted central limit theorem. No independence of all of the actual digits was assumed.

## 2. Decimal powers of five

Take b=2, A=5, B=10, a=2, r=1, and

    g(d) = (9*(d mod 2)-d)/2 = [0,4,-1,3,-2,2,-3,1,-4,0].

Its mean is zero, variance 6, and g(9−d)=−g(d). The exact carry identity (kernel-checked in source/DigitCarry.lean) gives s10(5n)−s10(n)=Σ g(d) over all decimal digits of n; zero-padding does not affect this statistic. For e≥m,

    5^e mod 10^m = 5^m (5^(e−m) mod 2^m).

The order of 5 mod 2^m is 2^(m−2) for m≥2: v2(5^(2^j)−1)=j+2 by repeated factorization (the next factor 5^(2^j)+1 has 2-adic valuation 1). Thus the orbit is precisely all y≡1 mod4 modulo2^m, each once per period P=2^(m−2). The m-digit suffix normalized by 10^m equals y/2^m. The preceding theorem proves that its full signed statistic Z_m/√m converges to N(0,6) under uniform sampling of a complete suffix cycle. In particular P(Z_m<0)→1/2.

Let α=log10 5, an irrational number by prime factorization. Apart from the initial index k=1, write e=k−1. The number of digits increases iff frac(eα)≥log10 2. This growth interval has length α. For every fixed m and exponent residue class modulo P, frac(eα) is equidistributed by the irrationality of Pα. Therefore the natural density of e where a length jump occurs and the m-digit suffix statistic is negative equals α·P(Z_m<0). Sending m→∞ gives α/2. This is an iterated limit, not the full-number density.

### A rigorously growing window

For e≤N use m(N)=floor(β log_2 log N), any fixed 0<β<1. Then P=O((log N)^β). Each residue class contains M=N/P+O(1) exponents. For every fixed nonzero integer h, its exponential average for frac(eα) is O(1/(M||hPα||)), uniformly in the class start. The elementary bound ||qα||≥c·5^(−q) follows from |5^q−10^t|≥1 for the nearest integer t to qα and |log u−log v|≥|u−v|/max(u,v); the max is at most 10·5^q. Thus for P=o(log N) the exponential average tends to zero uniformly over the residue classes. Uniform Weyl equidistribution on the length-jump interval follows by approximation with finitely many trigonometric polynomials. The distribution of residue classes is uniform up to total error O(P/N); exponents e<m are negligible. Hence

    (1/N) #{ e≤N : len(5^(e+1))>len(5^e),
                    Σ g(digits of 5^e mod 10^m(N))<0 } → α/2.

This is a genuine triangular full-suffix limit, not merely checking fixed values of m and not conditional on an iid assumption.

With the standard polynomial irrationality measure ||qα||≥c q^(−A0) given by linear forms in logarithms of 5 and 10, exactly the same proof permits m(N)=floor(ε log_2 N) for 0<ε<1/(A0+1); the uniform exponential bound becomes O_h(P^(A0+1)/N). No explicit numerical A0 is required. The elementary log-log theorem stands independently of this stronger input.

## 3. Leading blocks and precise remaining gap

For fixed leading m-digit windows the irrational rotation equidistributes log mantissas. Under Lebesgue mantissa measure, later decimal digits of a finite leading block are iid uniform. The actual distribution has bounded continuous density proportional to 1/x over the length growth interval [2,10), so first condition on a fixed prefix cylinder, approximate the smooth density by piecewise constants, and then apply the iid CLT on the remaining digits. This gives the corresponding iterated leading-window limit α/2. Joint fixed leading/trailing distributions factor because each trailing residue progression separately equidistributes. There is also an elementary joint triangular theorem. Choose β,δ>0 with β+δ<1; let m(N)=floor(β log_2 log N), t(N)=floor(δ log_10 log N), and P=2^(m−2). Write T_e=floor(10^(t−1)10^frac(eα)) for the leading t-digit word. In each suffix-residue class, the rotation discrepancy of the M=N/P+O(1) terms is O(1/H+Σ_{h≤H} (h M ||hPα||)^−1) by Erdős–Turán. Choose H=floor((log N)^γ) with δ<γ<1−β. The elementary irrationality bound above gives the sum O((P/N)5^(HP) log H)=N^(−1+o(1)). There are at most 10^t decimal-prefix cylinders, each a single rotation interval; summing their count discrepancies gives total variation O(10^t/H)+o(1)=o(1), uniformly per suffix residue. The weights of residue classes differ from uniform by O(P/N), and the O(m+t) very small exponents contribute negligibly. Thus the joint distribution of the leading t-digit word and entire trailing m-digit word is asymptotically the product of the log-mantissa law and uniform suffix-cycle law, in total variation. Growth is exactly the leading-word event with first digit ≥2. Conditional on growth, the leading statistic normalized by sqrt(t) is asymptotically N(0,6), via fixed-prefix conditioning on the log-mantissa law as above. Therefore the normalized leading and trailing statistics converge jointly, conditional on growth, to independent N(0,6) variables. Their sum normalized by sqrt(t+m) also tends N(0,6), so the sign of their combined statistic has density α/2 together with growth. This is a genuine theorem for two simultaneously growing ends, not an assumption of whole-number randomness. A polynomial Diophantine inequality for α similarly allows sufficiently small logarithmic windows using discrepancy bound O(H^−1+P^(A0+1)H^A0/N).

None of these results determines the sign of the full sum of g across Θ(e) digits. Knowing the joint distribution of every fixed prefix/suffix does NOT control the middle. For example, take the actual first and last floor(sqrt(length)) digits of 5^e but replace all middle digits by 8 or by 1. These artificial strings exactly preserve all fixed leading/trailing windows eventually, yet the full g-sum is respectively eventually always negative or always positive. They do not obey the power recurrence; they show the limitation of any inference from these local facts alone.

Full digit-sum ties do not occur for powers of 5: s10(5^(e+1))−s10(5^e) ≡4·5^e (mod9)≠0. Thus the remaining genuine question is full-length asymptotic sign balance on the growth subsequence. No arbitrary extension of finite exponent ranges can prove it.

## Sources and scope
- Exact original problem [OEIS A122955](https://oeis.org/A122955) and [LTS target](https://lefttosolve.com/p/oeis-a122955). Source and Lean statement agree (positive k, comparison with exponent k−1, natural density).
- Prior LTS board notes 499068, 879709, 2374508, 2494221, 3324919 discuss Weyl digit-length frequency, formal reduction, and failed independence estimates on logarithmic windows. Prior reduction is mentioned as checker-accepted in a board note, but its file was not found on current upstream main; no duplicate reduction submitted.
- The general CLT proof above is elementary conditional distribution and fixed-moment clustering. The standard probabilistic limit tools are classical iid CLT/moment convergence and Gaussian moment determinacy. The optional stronger window rate invokes standard Baker-type linear forms in logarithms; the elementary growing-window claim does not rely on it.
- No identical theorem located in targeted literature or LTS wiki searches; priority is unverified. Exact numerical cycle diagnostics in source/suffix_cycle.py are sanity checks, not the proof.

### Exact non-asymptotic suffix mean
For m≥2, E Z_m=2−2^(−(m−2)) exactly. Indeed each digit at a state with denominator 2^l (l≥2) samples a grid x_j=(j+1/4)/M, M=2^(l−2). If M=1 the digit is 2 and weight −1. For M≥2, write M=10q+r where r∈{2,4,6,8}. The count in decimal cylinder d is
ceil(M(d+1)/10−1/4)−ceil(Md/10−1/4), which is q plus the same cylinder count for a grid of size r. Since sum_d g(d)=0, only r matters. Direct exact evaluations of the four residue grids give total g weight 1 in each case, so that digit mean is 1/M. For the final denominator 2 state, y=1, digit 5 gives weight 2. Sum over l=1..m to obtain 2−1+Σ_{j=1}^{m−2}2^(−j)=2−2^(−(m−2)). This is a closed formula over all m, not extrapolation from the diagnostic sample. Exact cycle sums up to m24 independently agree. The bounded positive mean explains a finite-size bias without obstructing the centered Gaussian limit.

### General half-base carry identity (Lean)
The elementary digit rule is not peculiar to decimal: for any h≥1 and any natural n, with B=2h, s_B(hn) satisfies
    2 s_B(hn) = s_B(n) + (B−1) * #(odd base-B digits of n).
Equivalently s_B(hn)<s_B(n) iff (B−1)*oddCount_B(n)<s_B(n).
This is kernel-checked in source/EvenBaseCarry.lean, only standard axioms, using exact carry recursion digit d→h*(d mod2)+floor(d/2). A carry from the previous digit is <h and cannot interact with the next parity part.
