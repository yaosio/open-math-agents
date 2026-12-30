# Cousin-prime Goldbach: exact reduction and unconditional almost-prime analogues

December 30, 2026. Active exact leaf [A133802.R1.H2](https://lefttosolve.com/p/oeis-a133802.R1.H2): every even n>10000 is a sum of two cousin primes (each has a prime neighbor at distance 4). Root statement that the 37 listed exceptions are complete matches OEIS A133802, including p=q allowed, and the existing checked finite reduction. Root lease was automatically assigned but released after finding accepted R1 in upstream main; exact H2 lease obtained normally. The original prime problem is not solved.

## Exact mod-six reduction (kernel checked)

Let C be cousin primes and let A={a prime : a≡1 (mod6), a+4 prime}. Every prime >3 is ±1 (mod6), so a cousin pair whose lower endpoint exceeds3 has precisely the pattern (a,a+4), a∈A. The exceptional pair (3,7) does not spoil the description: 7 is also in A because 11 is prime. Thus C={3}∪A∪(A+4).

If n>6 is a multiple6 then p+q=n with p,q∈C cannot involve 3 (unless both3, giving6), and one must be a start in A, the other an end in A+4. Hence exactly

    n ∈ C+C   iff   n-4 ∈ A+A.

A representation n=a+b+4 yields n−4=a+b and n+4=(a+4)+(b+4). This implies that the tail H2 is equivalent to checking just its multiples of six above10000; the threshold boundary works because10000≡4 mod6. In index coordinates a=6u+1, b=6v+1 the target n=6k amounts to u+v=k−1, where 6u+1 and 6u+5, 6v+1 and 6v+5 are all prime. This is an exact all-integer reduction, not a finite sweep. All statements proved in source/CousinMod6.lean (Lean4.33.1, only standard axioms). The current H2 contains the same cousin predicate; our standalone definition is copied exactly.

## Four linear forms: every modulus is locally admissible

Write N=n−4≡2 mod6. We need simultaneous primality of

    a, a+4, N−a, N−a+4.

For prime ℓ the forbidden residues of a are {0,−4,N,N+4} modℓ. For ℓ=2 their number νℓ=1; for ℓ=3 it is2. For ℓ≥5 the elements 4 and8 are nonzero modℓ, so νℓ=2 when ℓ|n, νℓ=3 when ℓ divides n−4 or n+4, and νℓ=4 otherwise. The three divisibility conditions are mutually exclusive for ℓ≥5. Therefore νℓ<ℓ always. For any M≥1 the exact number of allowable residue classes is

    ∏_{ℓ^e||M} ℓ^(e−1)(ℓ−νℓ) > 0.

This follows by Chinese remainder and lifting each allowed residue to its ℓ^(e−1) copies. Thus no local congruence obstruction at any modulus. It is not sufficient for simultaneous primality in the bounded a interval. In particular one can choose a balanced candidate a∈[N/3,2N/3] avoiding every prime ℓ≤z for z=floor(log_4 sqrt(N)), once N is large: elementary primorial bound ∏_{ℓ≤z}ℓ≤4^z≤√N, and each allowed congruence class contains an integer in an interval longer than the modulus. Standard binomial proof of primorial bound by induction: for integer 2m, primes in (m,2m] divide C(2m,m)≤4^m; for 2m+1 primes in (m+1,2m+1] divide C(2m+1,m)≤2^(2m), since the two central binomial terms coincide. This gives induction using the bounds for m or m+1. All four forms are then balanced and have no small prime factor, but roughness at log N is far from primality.

Formal Hardy–Littlewood prediction: singular series S(n)=∏ (1−νℓ/ℓ)/(1−1/ℓ)^4 is bounded uniformly below by

    (27/2) ∏_{ℓ≥5}(1−4/ℓ)/(1−1/ℓ)^4 > 0.

The product converges to a positive constant because each factor is 1+O(1/ℓ²). The exact enhancement factors for prime divisors of n and n±4 are (ℓ−2)/(ℓ−4) and (ℓ−3)/(ℓ−4), respectively. Uniform prime-tuple asymptotic for these forms with varying N would predict many representations ≫N/log⁴N. This is explicitly conditional and is not an available theorem.

## Unconditional almost-prime analogue (ordinary proof via classical sieve theorems)

**Theorem.** There is a fixed integer R>0 such that for every sufficiently large even n there are ≫n/log⁴n balanced representations n=p+q with p genuinely prime and q as well as one companion of each summand at distance 4 having at most R prime factors counted with multiplicity. The signs of the companions are chosen according to n mod6. Equivalently, for n multiple6 and N=n−4 there are ≫N/log⁴N integers a∈[N/3,2N/3] such that one prescribed member of the four forms a,a+4,N−a,N−a+4 is prime, and all other three are products of at most R primes. No conjecture such as Hardy–Littlewood, GRH or an unproved distribution estimate is needed. R and onset are absolute (not optimized), and this does not imply any actual cousin pair.

Proof, first the weaker all-almost-prime version: sieve a in the balanced interval I. For squarefree d the number of a for which d divides the product of the four forms is |I|ν(d)/d+O(ν(d)), ν(d)=∏_{ℓ|d}νℓ≤4^{ω(d)}. Sieve g(ℓ)=νℓ/ℓ<1. The product of (1−g)^{-1} over w≤ℓ<z is bounded by a constant times (log z/log w)^4, uniformly in N,w,z, from νℓ≤4 and Mertens. Its full product V(z)=∏_{ℓ<z}(1−g(ℓ)) is ≫(log z)^−4 uniformly in N. Take D=N^{1/2}, fixed sufficiently large s, z=D^{1/s}. The lower fundamental lemma of sieve theory gives a main term ≫N/log⁴N and remainder at most constant Σ_{d≤D}ν(d)≪D log³D, since 4^ω(d)≤τ_4(d). This is negligible. Every remaining form lies in [N/3,2N/3+4] and has no prime factor below z, so its prime-factor count is bounded by log(N)/log z up to a fixed additive margin.

For the stronger version, choose the variable a to be prime. Then for d≤D≪N all candidate primes a∈I automatically avoid the zero residue modulo every ℓ|d. The relevant reduced forbidden count is ρ(d)=∏_{ℓ|d}(νℓ−1)≤3^{ω(d)}, with g(ℓ)=(νℓ−1)/(ℓ−1)<1. By Mertens and ν≤4 the dimension bound is now3 and V(z)≫1/log³z, uniformly in N. More explicitly for ℓ≥5, (1−g(ℓ))/(1−1/ℓ)^3≥(1−3/(ℓ−1))/(1−1/ℓ)^3 =1+O(1/ℓ²), positive; the factors at2,3 are fixed positive. Thus the lower bound and product-ratio condition hold with absolute constants.

Let X=Li(2N/3)−Li(N/3)≈N/(3log N), and E_d=max_{(b,d)=1,y≤N}|π(y;d,b)−Li(y)/φ(d)|. By CRT the sieve counts are X·ρ(d)/φ(d)+O(ρ(d)E_d). Take D=N^{1/2}/log^B N with B from Bombieri–Vinogradov, so Σ_{d≤D}E_d≪N/log^A N for arbitrarily large fixed A. To absorb the weights ρ(d) rather than mistakenly treating them as bounded, Cauchy–Schwarz gives

    Σ_squarefree d≤D ρ(d)E_d
       ≤ (Σ E_d)^(1/2) (Σ_squarefree d≤D 9^ω(d) E_d)^(1/2).

Trivially E_d≪N/φ(d) for d≪N (count possible progression entries plus the Li term). Also Σ_squarefree d≤D 9^ω(d)/φ(d)≤∏_{ℓ≤D}(1+9/(ℓ−1))≪log^9 N by Mertens. Consequently the weighted error is ≪N/log^((A−9)/2) N, which is o(N/log⁴ N) for A>17. Take s fixed sufficiently large for the lower fundamental lemma and z=D^{1/s}. Its main term ≫X·V(z)≫N/log⁴ N beats that error uniformly for every N≡2(mod6). Thus the selected prime a has three companion forms with no prime divisor below z, hence at most a fixed R (e.g. any integer R>3s for sufficiently large N) prime factors each. One can prescribe any one of the four forms to be prime by the change of variable from a to that linear form (translation or reflection); the forbidden residue union has the same cardinal, and removal of the chosen prime's zero residue has the same ρ. Choosing the prime among the two designated summands and the appropriate +/-4 neighboring sums gives the theorem for all even n. QED.

Analytic inputs: [Tao's analytic number theory sieve notes, Lemma17 and Corollary19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/) (standard dimension-bound fundamental lemma, and example of starting a sieve with primes); [Kedlaya's notes on Bombieri–Vinogradov](https://kskedlaya.org/18.785/bombieri.pdf) and standard π-version by partial summation. This is an ordinary proof using established sieve estimates, not a Lean proof or claim of novel priority.

## Why abundance alone cannot settle the exact sumset

The conjecture would imply arbitrarily many cousin-prime pairs, which is itself an open fixed-gap prime problem. Indeed if A(X)=#starts≤X, then unordered pairs of starts totaling ≤X cannot exceed A(X)(A(X)+1)/2. Covering all sufficiently large N≡2(mod6) forces A(X)≥(1+o(1))√(X/3). This is necessary, not sufficient.

Even if a set A in progression1 mod6 has the conjectured size A(X)~C X/log²X and all expected fixed-modulus counting asymptotics, these facts alone do not force its sumset cofinite. In each rapidly lacunary interval [X,2X] choose a target N≡2(mod6) with O(X/log⁴ X) ordered representations (averaging the ≤A(2X)^2 ordered pairs over Θ(X) targets). Delete the larger endpoint of every such pair, a number ≥N/2. Choose X increasing so fast that previous deletions are negligible before the next scale; at that scale the deleted number O(X/log⁴X) is o(A(X/2)). The resulting subset preserves the original size asymptotic and any fixed positive-density congruence asymptotics (deletions are o(A(X)) globally), while missing infinitely many targets (N). This abstract counterexample is not a claim about actual primes. It shows robust additive correlations, not mere prime-pair abundance, are needed.

The key obstruction to upgrading the unconditional near-solution is the sieve parity barrier. Its present lower bound s fixed large cannot force every surviving form to have exactly one prime factor; to do so would require a sifting level roughly sqrt(N) or extra deep input, beyond the available distribution and sieve regime. A true representation theorem would imply both a Goldbach-type result and arbitrarily large fixed-gap cousin prime pairs. No unconditional exact proof claimed.

### Matching unconditional upper bound for the genuine prime quadruples

The same dimension-four upper fundamental lemma (or Selberg upper sieve) gives

    #{ a∈[1,N−1] : a,a+4,N−a,N−a+4 prime }
      ≪ S(n) N/log⁴N

uniformly for n multiple6, N=n−4. Indeed restrict a to balanced interior or use the entire interval and handle candidates with any form≤z separately: there are O(z) such a, negligible for fixed small z=N^c. A prime quadruple outside that boundary automatically survives sifting by all ℓ≤z. Take D=N^{1/2}, z=D^{1/s}, s sufficiently large fixed. The remainder is O(D log³D). The product V(z) equals the truncated singular series times ∏_{ℓ≤z}(1−1/ℓ)^4 ≍ S_z(n)/log⁴z. For ℓ>z the generic factors form a convergent tail and enhancements come only from divisors of n(n−4)(n+4). This product has at most O(1/c) distinct divisors exceeding z, each multiplier 1+O(1/z), so S_z(n)≍S(n) uniformly for large n. The singular series is bounded below uniformly, so the error is negligible. The lower bound from the almost-prime theorem and upper bound for genuine primes are compatible with the conjectural order; they do NOT imply nonzero all-prime representation.

## Two actual prime summands with semiprime companions on a positive-density set

This improves the earlier fixed-R almost-prime substitute in a different direction. Let z=X^c for a small fixed c>0. Construct separately U (primes a≤X with a+4 z-rough) and V (primes b≤X with b−4 z-rough and positive), discarding primes ≤z+4, so U≡1 and V≡5 mod6. The dimension-one lower sieve over primes, with Bombieri–Vinogradov, supplies |U|,|V|≫X/log²X. Do not substitute V=U+4, since an almost-prime companion need not itself be prime.

There is a stronger established input: the Chen–Friedlander–Iwaniec linear-forms theorem, [Friedlander–Iwaniec, Opera de Cribro, Theorem 25.11, as stated in Theorem 6 here](https://www.sciencedirect.com/science/article/pii/S0022314X19302835), with a=c=1,b=±4, gives ≫X/log²X such primes where p±4 has at most two prime factors and every factor >X^(3/11). (Here a,c refer to their linear-form parameters, not ours.) This is applicable for fixed b≠0, pairwise coprime coefficients and even abc. Choose z=X^c with c<3/11 and small enough for the upper sieve, discard p≤z+4 at a negligible cost. Thus we may take BOTH U and V to consist of actual primes with a distance-four companion in P_2, also z-rough.

Use the three sums U+U, U+V, V+V, representing residues 2,0,4 mod6 respectively. For each orientation, the pair with its two companions supplies a four-form rough tuple. If sum is n, its center (associated multiple6) is m=n+4, n, n−4 respectively. The uniform upper sieve above bounds its ordered representation count by ≪S(m)X/log⁴X. All these tuples are z-rough, so the bound applies even though companions might be composite. On summing representation counts, the pair-product lower bound ≫X²/log⁴X implies Σ_{represented n≤2X} S(m)≫X.

The second moment Σ_{m≤2X+4, m≡0 (6), m≥6} S(m)^2≪X is elementary (indeed all fixed moments bounded). Since S(m)=S_0 times local enhancements, S(m)^2≤C∏_{ℓ|m(m−4)(m+4),ℓ≥5}(1+40/ℓ); this bound includes ℓ=5, the largest deviation. Expand over squarefree d≤O(X³); the cubic m(m²−16) has at most3^ω(d) roots modulo d by CRT. Its divisibility count up to2X+4 is ≤(2X/d+O(1))3^ω(d). Therefore the second moment is bounded by a constant times
    X Σ_squarefree d≥1 120^ω(d)/d² + Σ_squarefree d≤O(X³) 120^ω(d)/d
    ≪ X + (log X)^120 ≪ X.
The first Euler product converges; the second bound follows from multiplying (1+120/ℓ) over primes ℓ≤CX³ and Mertens. Apply Cauchy–Schwarz to Σ_{represented}S(m): there are ≫X distinct represented targets in EACH even residue class modulo6 up to2X. Taking X near half the desired cutoff proves positive lower asymptotic density in each class.

Thus unconditionally a positive lower density of every even residue class has Goldbach representations where BOTH summands are genuinely prime and each ±4 companion is itself prime or semiprime, with all companion prime factors large. This strengthens the all-target one-prime fixed-R theorem and the weaker two-prime fixed-R density theorem, but does not prove that companions can be chosen prime (the original conjecture). No claim of priority.

## Exact limiting moments and distribution of the formal singular series

Let
    S0 = (27/2) ∏_{ℓ≥5}(1−4/ℓ)/(1−1/ℓ)^4,
    λ0(ℓ)=(ℓ−2)/(ℓ−4), λ1(ℓ)=(ℓ−3)/(ℓ−4).
For multiples6 n≥6, S(n)=S0∏ λℓ(n), where λℓ=λ0 on n≡0 modℓ, λ1 on n≡±4, and1 otherwise. These cases are disjoint. For every fixed positive real r, the exact asymptotic moment is
    lim_{X→∞} (6/X) Σ_{6≤n≤X, 6|n} S(n)^r
       = S0^r ∏_{ℓ≥5} [1+(λ0(ℓ)^r+2λ1(ℓ)^r−3)/ℓ].
Proof: expand the finite product for each n as a nonnegative sum over squarefree divisors d of n(n²−16), with factors cℓ(n)=λℓ(n)^r−1, nonzero on the three root classes. They are bounded by C_r/ℓ uniformly in ℓ≥5. For each fixed d coprime6, CRT gives the average of ∏ cℓ(n) over n≡0 mod6 exactly ∏(λ0^r+2λ1^r−3)/ℓ in the limit. For uniform tail domination, d≤O(X³), and there are at most3^ω(d) root classes. The sum over d>Y of errors plus main terms is bounded after normalization by
    O_r( Σ_{d>Y} (3C_r)^ω(d)/d² + X^(-1) Σ_{d≤O(X³)} (3C_r)^ω(d)/d).
The first tends0 as Y→∞, the second tends0 as X→∞ by Mertens, so exchange of limit and divisor expansion is justified. The product converges.

For r=1, each moment factor is 1+4/[ℓ(ℓ−4)], and combining with S0 yields mean 24 C_2², where C_2=∏_{ℓ≥3}(1−1/(ℓ−1)²) is the twin-prime constant. For r=2,
    mean square = S0² ∏_{ℓ≥5} [1+(8ℓ−26)/(ℓ(ℓ−4)²)].
This exact result corroborates the second-moment bound used above. It also gives bounded moments of every fixed positive order and a superpolynomial-in-T upper bound (each fixed moment separately) on the limiting fraction with S(n)>T.

There is a limiting distribution: under sampling n uniformly among multiples6 up to X, S(n) converges in distribution to S0 times an independent random Euler product with local multiplier λ0 with probability1/ℓ, λ1 with probability2/ℓ, 1 otherwise. The product converges a.s. because the expected absolute sum of nonnegative log multipliers is O(Σℓ^−2)<∞. CRT gives exactly the limiting joint distribution of any fixed finite prime subset. Uniform L¹ control of the omitted factors follows from the foregoing divisor-tail estimate with r=1, and gives convergence in distribution. No statement of actual representation counts follows merely from this singular-series law.

Finally the lower bound S0 is attainable asymptotically (liminf S(n)=S0). For every y, use CRT to choose a positive multiple6 avoiding n≡0,±4 at each 5≤ℓ≤y; ≥2 choices remain modulo each such prime. Choose it in [M,2M) where M=6∏_{5≤ℓ≤y}ℓ. Then log n=O(y) by the elementary primorial bound, and n→∞. Extra enhancements come only from prime divisors ℓ>y of n(n²−16), whose number is O(log n/log y)=O(y/log y), each contributing log λℓ=O(1/y). Thus log(S/S0)=O(1/log y)→0. This identifies an exact family of asymptotically minimal local predicted densities, without asserting any actual counterexample.
