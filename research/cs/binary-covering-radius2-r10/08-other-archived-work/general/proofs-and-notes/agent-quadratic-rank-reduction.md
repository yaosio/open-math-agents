# Low quadratic rank in hypothetical A48, and rank-two contradiction

Scope: assume prior reductions establishing |W_A(t)|≤10 for every nonzero ambient character, centroid σ≠0, and pair multiplicity m_g≥1. This note is ordinary exact arithmetic, no Lean.

Let V=F2^10 and P=σ^⊥⊂V* (dimension9). For t∈P, weight w(t)=#a∈A with t(a)=1 is even. The map q(t)=w(t)/2 mod2 is quadratic: q(t+u)=q(t)+q(u)+Σ_{a∈A}t(a)u(a), by weight identity. On P, W_A(t)=48−2w(t) is divisible4, so at every nonzero t possible W=0,±4,±8, with q(t)=1 iff |W|=4.

Let m=m_σ≥1 and x_4,x_8 count nonzero t∈P with those magnitudes. Parseval restricted to P gives

    Σ_{t∈P} W_A(t)^2 = 512(48+2m).

Indeed sum over t∈P of χ_t(a+b) is512 precisely when a+b∈{0,σ}; ordered diagonal count48 and off-diagonal2m. Subtract trivial W0²=2304 and divide16:

    x_4 + 4 x_8 = 1392 + 64m.

As x_4+x_8≤511, x_4≤(652−64m)/3≤196. The weight of any quadratic form on dimension9 with polar rank 2r is either256 (if nonzero linear restriction on radical) or 256±2^(8−r) (if zero on radical), plus zero trivial case. This follows by symplectic pair normalization and character sum product. Hence only x_4=0,128,192. For x4=128 the form is hyperbolic rank2, radical dimension7, and m≤4. For x4=192 hyperbolic rank4, radical dimension5, m=1. The x4=0 doubly-even case and x4=192 have separate parent certificates.

## Eliminate x4=128 directly

Let R⊂P be radical dimension7, q identically0 on R. Choose u∈P with q(u)=1. Then entire coset u+R has q=1, and all 128 characters there have Walsh magnitudes4. Use quotient Q=V/K with K=R^⊥ (|K|=8, |Q|=128), and fix linear splitting V=Q⊕K. Let n_x=|A∩(x+K)|. Let F(x)=Σ_{a∈A∩(x+K)}(-1)^u(a); this integer-valued signed sum (using u on whole ambient vector) has Fourier transform on Q given exactly by W_A(u+t), t∈R. Thus all magnitudes4, and Parseval yields

    Σ_x F(x)^2 = 16.

Since F(x)≡n_x mod2, at most16 quotient fibers have odd n_x. Also the unsigned transform of n is W_A(t) on R. On R nonzero q=0, so W=0 or±8. Let z count ±8 among the127 nonzero t∈R. Then

    Σ_x n_x²=(2304+64z)/128=18+z/2≤81.5.

LHS is even because Σn=48. For odd n, n²≥2n−1 with equality precisely n=1; for even n, n²≥2n with equality n=0,2. Therefore Σn²≥96−#odd≥80. It follows Σn²=80, z=124, exactly16 odd fibers, all singleton; the other occupied fibers are sixteen doubles. Equality in signed norm16 gives F(x)=±1 on each singleton and0 everywhere else. In each double fiber, its pair direction d∈K therefore satisfies u(d)=1. Since u∉R, restriction u|K is nonzero, yielding only4 possible pair directions.

Exactly three nonzero characters t1,t2,t3 in R have W_A=0. For any nonzero quotient shift v∈Q, the ordered cross-fiber pair count is

    Σ_x n_x n_{x+v}
      = (2304+64 Σ_{t∈R\{0,t1,t2,t3}} (-1)^t(v))/128
      = (35−Σ_{i=1}^3 (-1)^ti(v))/2.

It must be even (pairs occur in opposite orders). Since the sum of three signs is -3,-1,1 or3, the only possible ordered counts are16 or18. Thus there are only8 or9 unordered crossing pairs for that shift, all eight physical syndromes in the v+K coset must be covered, and total excess there is at most1. (The parity also implies t1+t2+t3=0, not needed.)

But sixteen doubles and only four possible pair directions imply two distinct fibers have same internal pair direction d. Their quotient difference v is nonzero. If fiber pairs are {a,a+d} and {b,b+d}, their four cross pairs yield just two syndromes a+b and a+b+d, each twice. This incurs at least2 excess in v+K, contrary to preceding upper bound1. Contradiction.

Thus x4=128 cannot occur. This leaves only x4=0 or192 under prior hypotheses; neither is claimed closed by this note alone.

## Optional independent partial narrowing for x4=192 (not a full closure)

Radical R dimension5, K=R^⊥ dimension5, Q=V/K size32; K contains σ. The anisotropic characters of induced hyperbolic rank4 quotient P/R are the six u with q(u)=1. Each coset u+R has all magnitudes4. Hence its signed fiber sums F_u have zero autocorrelation at any nonzero shift v∈Q (Fourier of W² constant on that coset); equivalently the Fourier coefficient of the crossing sum multiplicities along restriction u to K is zero. Uniform baseline1 on K also annihilated, so the excess multiset e_v in that quotient fiber has coefficient zero for all six.

It follows that E_v=|e_v| is even, and cannot equal2: a two-element multiset could have all six coefficients zero only if difference of its two projected K/σ points evaluates1 on every one of six anisotropic characters. There is no such difference (check 16 vectors in F2^4, anisotropic set {3,7,11,12,13,14} spans affinely). Thus E_v=0 or even≥4 for every nonzero v.

Let z=count nonzero t∈R with W8, and c=31−z zero Walsh characters Z. Parseval gives Σn²=72+2z, so total within-fiber pairs=(Σn²−48)/2=12+z. Need cover31 nonzero kernel syndromes, hence z≥19. For v≠0,

    r(v)= unordered cross pair count
         = 35−Σ_{t∈Z}χ_t(v),
    E_v=3−Σ_{t∈Z}χ_t(v).

Evenness implies c odd and z even. Thus c∈{1,3,5,7,9,11}, every nonzero evaluation character on Z has signed sum≤3 and never1. c1 impossible (some nonzero v annihilates Z, giving sum1). c3 forces XOR Z=0, because allowed signed sums3,-1,-3 and excluding1 implies weights0,2,3, but if three independent then some eval weight1; dependent distinct nonzero triple has XOR0.

For c>3, Z spans all 5D R (otherwise a nontrivial v annihilates all Z, signed sum c>3). Thus Z gives a length-c dimension5 evaluation code, distinct nonzero columns, allowed weights b>0 with c−2b≤3 and ≠1. First two Pless moments: sum A_b=31, sum b A_b=16c, sum b(b−1)A_b=8c(c−1). Enumerate all nonnegative integer counts and impose nonnegative integral dual coefficients via exact MacWilliams (script agent-q192-radical-check.py). For c5,9 no solutions. c7 one solution (A2,A4,A6)=(9,19,3); c11 two ((A4,A6,A8,A10)=(9,19,2,1) or (10,16,5,0)). All survivors have only even weights, so XOR Z=0. Thus c3/7/11, and every E_v divisible by4. In any excess4 fiber its projected four K/σ locations are distinct (repetitions would force two distinct opposite locations to evaluate opposite on all six anisotropic u, impossible as above), with XOR0 (all six characters see even parity, and span4D). Hence they form affine2-plane whose 2D annihilator is disjoint from anisotropic characters, i.e. totally singular for q.

These conditions are supplementary only. Parent has separate exact Farkas closure of x4=192 using 19/29 split certificates; this section does not claim an independent full proof of that case.
