# A density-one cousin-prime Goldbach relaxation

Dec 30, 2026. Ordinary proof, independently audited, adapting established weighted-Chen and transference machinery. Not a proof of actual cousin pairs.

**Theorem.** Except for a set of even integers of natural density zero, every even n is p+q with p,q prime and each having a companion at distance 4 which is prime or a product of at most two primes. Signs may depend on n mod6. No power-saving exceptional bound claimed.

## 1. Fixed shift adaptation of weighted Chen

Matomäki–Shao, *Vinogradov’s three primes theorem with almost twin primes*, https://arxiv.org/html/1512.03213v2, Theorem 2.6 (via Proposition 7.3, Section 10 and generalized weighted Chen Theorem 6.4): for shift +2 and compatible b,W it supplies a uniform positive lower bound for a Fourier-simple nonnegative Bohr weight on primes Wn+b whose shifted partner is P2 and rough.

The same proof is valid for h=±4. Set L1(n)=W(Qn+c0)+b, L2=L1+h. Here W includes2,3; take residues b,b+h coprime W and corresponding c0 modulo Q for both forms. Theorem6.4 itself concerns general admissible linear forms. In verification (10.1)–(10.3), change of variable p=L1 makes companion divisibility the prime residue p≡−h mod r in (10.1); L2=mp makes the other divisibility the product residue mp≡h mod r in (10.2). The estimates Lemmas8.1,8.2,8.4,8.6 concern general reduced residues, for (r,QW)=1 in particular r odd, so ±4 are admissible exactly as ±2. The determinant contributes only prime2 already dividing W. Boundaries move by a fixed h, harmless in the interval estimates. Other size and factorization hypotheses are unchanged. For p>w the two excluded roots remain distinct because h has no prime factor other than2, hence the CRT count of compatible c0 and Fourier summation via Lemmas7.4–7.5 are identical. For h<0 choose a positive representative b with b+h>0 (compatible residues already ensure this or adjust by W). Thus the same Bohr bound applies to either shift, with absolute lower constant.

More explicitly, for fixed Fourier complexity B, sufficiently large w in terms of B, W=∏_{p≤w}p, compatible b, T large and |t|≤5T, the weighted count of n∈[T,2T) with Wn+b prime and Wn+b+h∈P2 with all factors≥T^(1/100) is at least
    δ (W/φ(W))² (log T)^−2 [Σ_{T≤n<2T}χ(t−n)−T/w^(1/3)],
for nonnegative Fourier-simple χ. A smaller positive absolute δ may be used for both fixed h. This is a fixed-shift adaptation, not a verbatim statement of their published +2 theorem.

## 2. Binary transference by a common smooth Bohr cutoff

Work in cyclic group G of order M=8T. Pick two shifts h_i∈{±4} and compatible residues b_i mod W. Define f_i supported on [T,2T) by normalized weight c(log T)^2(φ(W)/W)^2 times the indicator of the preceding prime/P2 conditions. The restriction estimate Matomäki–Shao Proposition 5.1 gives Σ|hat f_i|^(5/2)≤K with K absolute, since both forms are power-rough and the pair singular series is at most (W/φ(W))² for w≥5. Choose ρ<1/100 to handle T versus M.

Let Ω contain 1 and all Fourier frequencies where either |hat f_i|≥τ. Its size≤1+2Kτ^(−5/2), uniformly in W,T. Take the nonnegative even smooth Bohr cutoff χ_{Ω,η} of their Definition 2.1, with η<1/200. This has bounded Fourier complexity depending on τ,η, mass ||χ||_1≥(η/2)^|Ω|, and by Lemma3.1 its relative mass outside distance 2ηM from zero is O(η). For each ξ∈Ω, the normalized Fourier coefficient of χ differs from 1 by O(η): on the Bohr set phases are close to1, and outside it the relative mass is O(η). All normalized coefficients have magnitude≤1. Norms and convolution use normalized counting measure.

Put g_i=f_i*χ/||χ||_1. For t∈[1.1T,1.9T], the Bohr core lies inside the summation interval, as 2ηM<0.1T. The fixed-shift weighted bound therefore gives g_i(t)≥δ′>0 with δ′ absolute, after choosing w sufficiently large in terms of η and the upper bound on |Ω|, then T large; c fixed absolute. This order of choices is valid although Ω itself depends on W,T. For m∈[2.5T,3.5T], at least 0.3T possible decompositions have both arguments in [1.1T,1.9T], yielding g1*g2(m)≥(0.3/8)(δ′)^2.

By Parseval,
    ||f1*f2−g1*g2||_2²
      = Σ |hat f1 hat f2|² |1−(hat χ/||χ||_1)^2|².
On Ω this is O_K(η²), since Fourier sup is bounded by the restriction norm. Off Ω both coefficients have magnitude<τ, and |hat f1 hat f2|²≤τ^(3/2)|hat f1 hat f2|^(5/4). Its sum is at most Kτ^(3/2) by Cauchy–Schwarz. Thus for any desired ε>0, first choose τ,η sufficiently small, then choose w and T as above; Chebyshev gives at most εM exceptional m in that central target interval where f1*f2(m)=0. There is no modular wrap for actual f_i supports [T,2T) because sums are <4T=M/2. Each nonzero convolution gives a genuine pair of primes with their P2 companions.

This argument uses only separate restriction estimates for the two weights, no mixed pseudorandom majorant or assumption that the Chen weights themselves are nonnegative sieve minorants. The actual indicator weights f_i are nonnegative.

## 3. Every even residue class, global density-one

For an even target residue r mod W, choose (h1,h2)=(+4,+4) if r≡2 mod6, (−4,−4) if r≡4, and (+4,−4) if r≡0. For each prime ℓ|W find b1,b2 with b1+b2≡r modℓ and b_i,b_i+h_i nonzero. At ℓ=2 use both odd; at ℓ=3 the chosen orientations give precisely the required sum; at ℓ≥5 at most four residues of b1 are forbidden, so one exists. CRT chooses compatible representatives b_i in [1,W]. For fixed target residue transform m=(n−b1−b2)/W.

Cover large m by intervals [2.5T,3.5T] for geometrically spaced T with ratio at most7/5 (round endpoints or choose e.g. ratio4/3). Each T contributes ≤8ε T exceptions. The sum of T through the target cutoff is O(N/W), so each residue contributes O(εN/W) exceptions, and over W residues total O(εN). Bounded initial scales depending on W,τ,η make o(N) contribution. Since ε is arbitrary, missing even targets are o(N), proving the theorem.

This is an ordinary proof using published estimates with explicitly checked fixed shift adaptations. No claimed novelty priority. Grimmelt–Teräväinen 2025 https://arxiv.org/html/2508.16400v1 proves a stronger power-saving exceptional result for the standard +2,+2 Chen case; we do not claim a verified power-saving adaptation to ±4. The actual A133802 asks for both companions to be prime, not merely P2, and remains open. This density-one theorem also implies every large even integer is sum of four prime summands each with a P2 companion at distance4, by intersection of two co-density-one even sets; this is a weaker four-summand statement, not the original pointwise two-summand statement.
