# Independent parity audit and distinct-fiber obstruction

Ordinary exact proof, no search or Lean. This supplements subspace-slice-parity.md. The original even-XOR argument is sound: 2-miss XOR-zero profiles have two doubled and two missing points forming an affine plane; precisely four nonzero output characters see magnitude8. The strict Walsh bound and exceptional impossibility by odd sum of squares are valid. A stronger integer congruence gives a simpler ending, and also an independent proof eliminating the odd-XOR distinct-extra-fiber architecture.

## 1. Strengthen the even component support bound

Let g:F2^5→F2 have even weight, with all nonzero-shift autocorrelations C(d)∈{0,±8}. In the architecture every even representative component satisfies this by the at-most-three misses (|C|≤12) and divisibility8. Let k count nonzero autocorrelations. Walsh coefficients W(t)=4z(t) with z integer. Parseval and autocorrelation identity give

    Σ z²=64, Σ z⁴=128+8k.

The original arithmetic argument yields k≥9. Since z⁴≡z² (mod3), 128+8k≡64 (mod3), so k≡1 (mod3) and **k≥10**. In the XOR-zero case all 15 nonzero components therefore contribute ≥150, contradicting at most 30·4+15=135 without even the exceptional parity argument.

If k=10, Σz⁴=208. Thus Σ z²(z²−1)=144, and |z|≥4 is impossible (one term≥240). If n_j counts |z|=j, then n₂+6n₃=12 and n₁=16+15n₃. Their sum n₁+n₂+n₃=28+10n₃≤32 forces n₃=0. Therefore the absolute Walsh spectrum is exactly four 0s, sixteen 4s, twelve 8s.

## 2. Distinct extra fibers force two even components with exact minimal spectra

Take the slice architecture H16 in one hyperplane and a graph f plus two extras in the opposite hyperplane. Suppose the extras occur in distinct fibers u,v with nonzero offsets a,b. Let e=u+v≠0 and s=Σ f(x) in F2^4. Each of four choices of representative graph gives XOR s,s+a,s+b,s+a+b. By the even-XOR obstruction, s lies outside span(a,b). Add a linear map to f to normalize f(u)+f(v)=0 (linear automorphism of the ambient difference basis, preserving offsets and XOR). Choose any nonzero output character λ satisfying λ(a)=λ(b)=1; such character exists also if a=b.

For nonexceptional nonzero input shift d≠e, the full B contains exactly18 unordered pairs separated by d. Its 16 output values must be covered, so the 18 output multiset is all16 values plus two excess members E1,E2. Each representative graph removes one output from each of two pairs of alternatives:

    f(u)+f(u+d), f(u)+a+f(u+d)
    f(v)+f(v+d), f(v)+b+f(v+d).

The two alternative signs under λ are opposite in each pair. Write t_d=E1+E2. Of the four representative scalar functions, exactly two have even weight. A nonzero even autocorrelation is ±8, and its value is twice the sum of the two excess signs minus the two removed signs. Nonzero even autocorrelation therefore requires both excess signs equal and the two removed signs both opposite. If λ(t_d)≠0 this is impossible; if λ(t_d)=0 exactly one representative choice satisfies it, necessarily even. Thus the two even representatives have total ordinary nonzero-shift support exactly #{d≠0,e: λ(t_d)=0}.

XOR of the full output multiset gives

    t_d=s+a+b+f(u+d)+f(v+d).

The right side defines t_d also for d=0,e, when t_d=s+a+b. Put σ=λ(s), and let C(e) be autocorrelation for original f's scalar λ∘f. Over all 32 d, the signed sum of λ(t_d) equals (−1)^σ C(e), because λ(a+b)=0 and normalization f(u)+f(v)=0. The count of ordinary eligible shifts is therefore

    16 + (−1)^σ C(e)/2 − 2·[σ=0].

The two even representatives each need at least10 nonzero shifts and each has at most one exceptional shift, requiring at least18 ordinary eligible shifts.

If σ=0, original graph is even, C(e)∈{0,±8}, hence C(e)=+8 and ordinary count=18. Both even representatives are original graph and graph with both representative choices toggled; at e their paired signs are unchanged by flipping both, so both exceptional autocorrelations equal +8.

If σ=1, original graph is odd; C(e)≡4 (mod8), |C(e)|≤12, so the count condition implies C(e)≤−4. If C(e)=−12, changing exactly one representative flips the sign for the {u,v} derivative pair, originally +1 by normalization, changing C(e) by −4 and giving impossible −16 in an even representative. Thus C(e)=−4, ordinary count=18, and both even representatives have exceptional autocorrelation −8.

In either case the two even choices have combined support20, both individually exactly10. They differ by two input-bit flips at u,v.

Optional additional direct restriction: at exceptional e, the full B has 19 outputs = all16 plus three excess E. Baseline graph subtracts a,b,a+b from this. Since λ(a)=λ(b)=1, χ(a)+χ(b)+χ(a+b)=−1. Therefore C(e)=2(Σ_{x∈E}χ(x)+1). The forced +8/−4 values show every x∈E has λ(x)=λ(s), simultaneously for all λ(a)=λ(b)=1. For independent a,b this forces E⊂{s,s+a+b}; XOR E=s means even multiplicity of s+a+b. For a=b it forces E={s,s,s}.

## 3. The exact two-spectrum configuration is impossible

Let g,g' be these two even Boolean functions, each with k=10. Translate input so u=0 and v=e, and add a common Boolean constant so g(0)=0. Their Walsh coefficients differ by −4 on the halfspace

    J={t:t·e=g(e)},

and are equal off J: this is because both input signs are flipped, with the contribution at 0 equal to 1. In the σ=0 case g(e)=0 and C_g(e)=+8; in σ=1 case g(e)=1 and C_g(e)=−8. In either case (−1)^g(e) C_g(e)=+8.

Since W'=W−4 on J, writing z=W/4 gives z' =z−1 on J. Both global absolute spectra are four 0s, sixteen 1s, twelve 2s in z units. Thus on J only z∈{−1,0,1,2} is possible, and equal absolute spectra imply #z=−1=#z=2=A, #z=0=#z=1=B. Since |J|=16, A+B=8. Additionally,

    Σ_{t∈J} z(t)² = (1024 + 32·(−1)^g(e) C_g(e))/32 =40.

This is 5A+B, implying A=8,B=0. So W/2 on J takes only −2 and +4, each eight times.

Identify J with the 16 characters on a linear complement to span(e) (an affine character coset if g(e)=1). The restriction W/2 is a Walsh transform there of a ternary-valued function p∈{−1,0,1}: explicitly choose a representative x in a linear complement of e, and a fixed t0∈J, then

    p(x)=(-1)^(t0·x) [(-1)^g(x) + (-1)^g(e) (-1)^g(x+e)]/2.

By inverse Fourier, at every nonzero x in the complement,

    p(x) = (6/16) Σ_{t in eight-positive subset} (-1)^(t·x),

since the constant −2 component sums to zero. The sum is integer, so integrality of p implies 8 divides that sum and p is divisible by3. But |p|≤1, hence p(x)=0 for every nonzero x. Its Walsh transform would be constant p(0), contradiction to taking −2 and4.

Thus no graph plus two extras in distinct fibers can coexist with a complete 16-point subspace slice on the other side. Combined with even-XOR obstruction and core agent's independent same-fiber/odd-weight argument, this closes that structured architecture, not unrestricted 50-point difference bases.

No external submissions; no Lean.
