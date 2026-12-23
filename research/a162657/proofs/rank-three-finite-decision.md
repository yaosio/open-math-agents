# Rank-three SCC witness class is finitely decidable
2026-12-23. Human-readable rigorous proof; the finite-witness and executable decision theorem have now also been fully checked in Lean (see addendum). This is not a solution to A162657 and does not assert SCC rank ≤3 is sufficient.

Write D(m)=m/gcd(m,σ(m)), G_s(L)=sum_{i<L}s^i, and row(p,e)=G_p(e+1)/p^e. A paid block H from external stock F>0 satisfies H|Fσ(H); Z=Fσ(H)/H is a positive integer. As previously proved, any witness whose prime-credit graph has SCC rank ≤K admits a topological order of its SCC blocks, each paid from its current stock. Every such path starting from n has residual stock bounded by C(n,K)=4(4K²+1)n² and total prime rank bounded by K²(C(n,K)+1). (Lean: CyclicBlockWalk, CyclicRankBound, SCCRankBound.)

## 1. General rational reveal, proved directly

For an SCC block of at most three distinct prime rows, set C0=2 and C_{i+1}=24 F C_i³+1. At threshold C, approximate each row as follows.

- If p^{e+1}≤C use the exact row.
- If p≤C but p^{e+1}>C use the full limit p/(p−1).
- If p>C use 1.

Products of the approximants Q have a denominator dividing the product of at most three integers ≤C; in particular one can write Q=u/v with 0<v≤C³. If exact t=Z/F differs from Q then its rational gap is at least 1/(F C³).

All rows and approximants lie in [1,2]. Suppose at the larger threshold C'=24FC³+1, no new base or full power is revealed. Each formerly unknown large base then has p>C' and its row differs from 1 by <1/C'. Each formerly known base with unrevealed power then has p^{e+1}>C'; its row differs from p/(p−1) by 1/((p−1)p^e)≤2/p^{e+1}<2/C'. The absolute difference between the products of three row factors is ≤4 times the sum of individual differences, by telescoping. Thus |t−Q|<24/C'<1/(FC³), contradiction. (If fewer than three rows, the same upper bound is valid.) Whenever there is not exact equality, at least one of at most six facts (a base, or a full prime power) is newly revealed.

After six steps either every prime power is ≤C6, giving H≤C6³, or an exact saturation equality occurs. This argument is independent of the previously archived general bound (TwoStageRankCap) and uses the same rational-gap idea.

## 2. Classification of saturation equality for rank ≤3

Cancel the exactly known rows. Let R be the remaining nonempty set of unresolved bases, U⊆R those approximated by p/(p−1). The equality is
  ∏_{p∈R} row(p,e_p) = ∏_{p∈U} p/(p−1).
If U=∅, the right side is 1, impossible. If R consists only of odd primes, the left side has odd denominator whereas the right side has odd numerator over an even denominator, impossible. Hence 2∈R and, since C≥2, 2∈U. If U=R equality fails since all finite rows are strictly below their limits. Thus the only cases are |R|=2,U={2}; |R|=3,U={2}; or |R|=3,U={2,r}, where r<s are the unresolved odd primes (bases are selected by threshold).

The first two cases say σ(H_R)=2H_R. An elementary Euclid–Euler argument: write even H_R=2^a u with u odd, A=2^{a+1}; then (A−1)σ(u)=A u. Since gcd(A−1,A)=1, u=(A−1)v and σ(u)=u+v. If v>1, separate divisors 1,v,u give a contradiction. Thus v=1, σ(u)=u+1 and u is prime. So R consists of exactly two primes; the |R|=3 case cannot occur. If the perfect pair is a proper subset of a supposed genuine three-vertex SCC, it has no outgoing edge to the remaining odd prime: its σ-value is exactly twice its own product. That contradicts strong connectivity.

The last case says
 row(2,a)row(r,b)row(s,c)=2r/(r−1), a,b,c≥1, 2<r<s prime.
Putting A=2^{a+1}, B=r^{b+1}, the equality is exactly
 (A−1)(B−1)G_s(c+1)=AB s^c.                                      (★)
Lean: RankThreeSaturationHigh.core_of_ratio.

## 3. Complete classification of (★)

Let K=(A−1)(B−1), D=A+B−1; (★) gives K G_s(c)=D s^c. Also G_s(c+1)|AB (coprime to s), hence s^c≤AB. Two geometric-sum identities give
 D(s−1)<K≤Ds.
Consequently s=ceil(K/D), s≤min(A,B)−1 and min(A,B)≤4s. If A>B², then D(B−2)<K<D(B−1), forcing s=B−1 (even), impossible. If B>A², similarly s=A−1.

### c≥4
If s=A−1 then (★) reduces to (B−1)G_s(c−1)=(s+1)s^{c−1}; coprimality makes G_s(c−1)|s+1, impossible for c≥4. Thus both A≤B² and B≤A². For m=min(A,B), AB≤m³, m≤4s, s^4≤AB, so m⁴≤256m³ and m≤256. Thus A,B≤65536, s≤64, a≤15, b≤9, c≤13. The uniquely determined s=ceil(K/D) leaves a finite exact check with no solutions; independently replayed by rank-three-saturation-replay.py. Lean structural bound: RankThreeSaturationHigh.high_exponent_bound; finite kernel check: RankThreeHighCertificate.finite_high/no_high.

### c=3
Put m=min(A,B), M=max(A,B), k=m−s≥1. From m≤4s, s³≤mM follows m²≤64M. The inequality K≤Ds gives D(k−1)≤m(m−1)≤64D, so k≤65. Solving (★) gives
  [k s²+k s+k−1] M = (s+k−1)(s³+s²+s+1).
For k=1, M=s²+1 and m=s+1 are both even, contradicting odd B. For k≥2, polynomial division shows the denominator divides the positive remainder
  (k−1)(k²+2ks−1).
Indeed multiply the numerator by k² and subtract the denominator times k²s+k(s²−s)+1. If s≥3k this remainder is smaller than the denominator, impossible. Thus 2≤k≤65 and 3≤s<195. The exact finite check again finds no solution satisfying M≥m. Both structural reduction and the entire finite check kernel-verified (RankThreeSaturationCubic.cubic_small, RankThreeCubicCertificate.no_cubic).

### c=2 (elementary, no Nagell–Ljunggren assumption)
G_s(3)=s²+s+1 is odd and divides AB, so G_s(3)=r^e with e≥2, e≤b+1. Put L=B/G_s(3), a power of r. Expanding (★) gives
 (A−1)(L(s+1)−1)=L s².
Since gcd(L,L(s+1)−1)=1, L|A−1. Write A−1=Lh, then h(L(s+1)−1)=s². For L>1, the second factor exceeds s and therefore equals s² (s prime), forcing s+1 | s²+1. But s+1 also divides s²−1, contradiction. Thus L=1, h=s, and s=A−1 is a Mersenne prime. If a+1 is even, factor 2^{a+1}−1 to force a+1=2 and s=3, contradicting odd r<s. If a+1 is odd, s≡1 mod3, and s²+s+1≡3 mod9. Its being r^e, e≥2, forces r=3 and also divisibility by 9, contradiction. This proves the quadratic case without invoking deeper Diophantine results (Lean: RankThreeQuadraticElementary.no_quadratic). (For comparison the general n=3 Nagell–Ljunggren case in Bugeaud–Mihăilescu, Math. Scand. 101 (2007) Theorem NL(ii), also excludes it, but is not needed.)

### c=1: exactly two possibilities
(★) becomes (A+B−1)(s+1)=AB. Write D=A+B−1=αβ, α=2^i and β=r^j since D|AB. Thus A=α x, B=β y with x=2^{a+1−i}, y=r^{b+1−j}. Then
 αβ=αx+βy−1, xy=s+1, α>y, β>x.
Consequently (α−y)(β−x)=s. Since s is prime, one factor is 1 and the other s.

If α−y=1, then β=A−1 and β>s>r, so r^j+1=2^{a+1} with j≥2. This is impossible: if j even, r^j+1≡2 mod4; if j odd≥3, factor r^j+1=(r+1)[1+r(r−1)G_{r²}((j−1)/2)], the second factor odd and >1. Thus it cannot be a power of 2.

If β−x=1, then α=B−1, so r^{b+1}−1 is a power of 2. If b+1 odd≥3 the odd geometric divisor is >1, impossible. If b+1 even, r^{(b+1)/2}−1 and r^{(b+1)/2}+1 are powers of 2 differing by 2, so r=3,b+1=2. Now α=8 and j∈{1,2}. If j=1, β=3,x=2,y=3 giving A=16,s=5. If j=2, β=9,x=8,y=1 giving A=64,s=7. These are exactly H=120 and H=672, both triperfect. The combined classifier is RankThreeSaturationComplete.classify/only_two_blocks. Lean: RankThreeLinearClassification.linear_classification. Independent weaker explicit bound in RankThreeSaturationLinear.linear_exponent_cap.

## 4. Finite decision

Every genuine rank-three paid SCC block from stock F has H≤max(C6³,672); rank-one/two blocks have the prior explicit bound D2(F)=(8F²(4F(F+1)+1)³)²+F except removable even-perfect rank-two blocks.

For target n set L=148n², C0=2, C_{i+1}=24 L C_i³+1, 
  B(n)=max(C6³,672,D2(L)), R(n)=9(L+1).
A witness with every SCC of rank ≤3 admits the topological paid-block path. The path residual bound is ≤L, and rank ≤R(n). If it includes a perfect binary SCC, remove it: its ratio is 2, the complement is odd, hence its reduced denominator is unchanged. No other SCC is modified (edges depend only on the individual remaining prime-power rows). Every remaining block has size ≤B(n), their number ≤R(n). Therefore some witness in the class has size at most B(n)^R(n). Conversely any checked witness within that finite bound is a witness in the class. This decides the class with no arbitrary cutoff; the bound is computationally enormous and does not imply practical exhaustive enumeration for 17^8·101. It provides no proof that rank three suffices.

Next structural question: Can practical rank-three candidate bounds exploit the above complete saturation classification, rather than the enormous rational-reveal bound? A finite exact negative for rank three at a two-prime target would rule out yet another restricted witness class, not the A162657 conjecture.


## 5. Full formal verification completed 22:30 UTC
The previously ordinary rational-reveal and size arguments are now formalized rather than externally assumed. ThreeRowApprox.error_same bounds a row error at a larger threshold; ThreeRowReveal.strict_reveal and bound_or_saturation give the six-step reveal. ThreeRowSaturationSplit.binary_unresolved proves the parity obstruction. EvenPerfectTriple.no_even_perfect_triple proves the elementary divisor-sum obstruction to an even perfect three-row block. RankThreePaidBlock.classify_approx and row_bound combine them with RankThreeSaturationComplete; RankThreeBlockSize.size_or_split obtains the cap or a removable perfect factor. RankThreeFiniteSCC.bounded_witness and finite_iff obtain the explicit bound for ordered Bank3 witnesses. Finally BankDecision.bankDecide_iff is a structurally terminating Boolean search for the ordered rank-K bank class, and RankThreeDecision.solve_iff proves a Boolean decision for the entire rank-three class at every positive n. All Lean axioms are standard propext, Classical.choice, Quot.sound; no native_decide or sorry. The witness class remains restricted and the bound is enormous, not a claim of practical exhaustive search.

Related reusable result: for even H=2^a r^b s^c with 2<r<s prime and a,b,c>0, if σ(H)/H is an integer k then k=3 and H is 120 or 672 (EvenThreeMultiperfect.classify, Lean). Row saturation bounds give 1<k<4; even perfect triples are impossible, and if r≥5 then k≤35/12<3. Thus r=3 and the complete saturation classifier gives the two blocks. For odd H with at most three distinct primes, the index is <3; any integer index other than 1 would be 2, excluded by Nielsen's established lower bound on the number of primes in an odd perfect number (https://arxiv.org/abs/math/0602485). So ordinary corollary: a free integer-abundancy block of rank≤3 is 1, a perfect binary block, or 120/672; its numerator index contains no prime outside its own support. Disjoint free low-rank blocks cannot supply target charge. This does not exclude high-rank free blocks.
