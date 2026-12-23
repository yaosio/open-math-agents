# Single-root reserve and target-charge alternative (2026-12-23)

Notation: D(m)=m/gcd(m,σ(m)); G_s(L)=Σ_{i=0}^{L-1}s^i; a paid block H from stock F satisfies D(H)|F, equivalently H|Fσ(H). The full A162657 conjecture and official two-prime leaf are open. The results below are local Lean kernel proofs, not accepted official solutions.

## 1. A large root need not have a rich original stock

For p,q prime, thresholds K,M,t≥0, define B_0=0 and
B_{i+1}=(max(p,q,2,B_i)!)^{max(K,M,i+1)}.
If r>B_t is prime and r∉{2,p,q}, there is H>0, gcd(H,2pq)=1, D(H)|r, with every prime factor ≤r, such that at least one holds:
- 2^t divides σ(H);
- p^K divides σ(H) or q^K divides σ(H);
- an unused prime s≤r, s∉{2,p,q}, gcd(s,H)=1, satisfies s^M H | rσ(H).

Proof by induction on t. The t=0 case H=1. For t>0, take the root r. If its numerator r+1 carries a threshold target or binary credit, stop. Otherwise if some eligible odd child s divides r+1 with s^M|r+1, stop with the paid block r and its unused stock s. If an eligible child is larger than B_{t-1}, recursively use its block and attach r. Since an odd child of r+1 is ≤(r+1)/2<r, the new root is coprime to the subtree; the two funding inequalities multiply, preserving any unused powered reserve. The root contributes another factor 2. If none of those possibilities occurs, every prime factor of r+1 is at most max(p,q,2,B_{t-1}) and every exponent is at most max(K,M,t), so r+1 divides the factorial power B_t, contradicting r>B_t. The preparatory H constructed by this proof is a descending path of distinct odd primes.

Formal: DescendantPoweredReserve.large_root_reserve. This is a structural dichotomy, not a proof that the target-charge alternative can always be turned into a witness.

## 2. A paid powered descendant supplies two independent steering modes

Let odd primes p<q, base s prime distinct from p,q.
There exists T>0 with Tp≤p³ and
v_p(G_s(Tp))=v_p(G_s(T))+1, v_q(G_s(Tp))=v_q(G_s(T)).
When p does not divide q−1, Tp≤p².

Proof: if s≡1 mod p choose L=p; otherwise L=p−1 by Fermat and p∤s−1. Then p divides G_s(L). LTE increases its p-credit by one under multiplication of the length by p. If q already divides G_s(L), LTE preserves q-credit. If q does not divide G_s(Lp), both modes have zero q-credit. Otherwise select Lp,Lp² instead, a stable q-active pair. Since L≤p, the largest length is ≤p³. If p∤q−1, the least q-return gate divides q(q−1), so multiplication by p cannot activate q. This saves a factor p. Formal: ShortPoweredMenu.short_lengths/sharper_lengths.

Set M=p³−1, or M=p²−1 if p∤q−1. Suppose F>0 divides G_q(d), R>0 is coprime to pq, s∉{p,q} prime, gcd(R,s)=1, and s^M R | Fσ(R). Both blocks H_0=R s^(T−1) and H_1=R s^(Tp−1) are paid by F. Their q-credits agree, say c=v_q σ(H_0), and their p-credits differ by one. Therefore for all a,b>0 with d|b+c+1, some m has D(m)=p^a q^b. This is an infinite family with a completely unrestricted: y=b+c, x_i=a+v_p G_q(y+1)+v_p σ(H_i). One of x_0+1,x_1+1 avoids the exact q-return gate g≥2, because they differ by one. The chosen p-row has no q-credit and H_i's debt is paid by G_q(y+1) as F|G_q(d)|G_q(y+1). The exact target valuation ledger closes.

If p,q both divide G_s(T), additional copies allow a stronger menu: reserve s^(T q^J p−1)R|Fσ(R) gives every shift c+i for 0≤i≤J by choosing lengths Tq^i and Tq^ip (LTE, source charge advances by i). This is a precise consecutive set of b residue classes, not density or all b without the requisite stock.
Formal: ShortPoweredMenu.short_budget_period and UniformPoweredDescendantSteering.paid_power_menu.

## 3. Large neutral starting roots and exact remaining gap

For squarefree odd source index d with p,q and prime marker ell>q dividing d, take a prime r dividing Φ_d(q). Such a factor exists. The cyclotomic order identity says d=ord_r(q) or d=r·ord_r(q). Hence ell≤r; r differs from both targets and 2. Moreover p,q|ord_r(q), so p,q|r−1; neither divides r+1. Also r|G_q(d). No unproved primitive prime distribution is required.

For any K, choose ell>B_M with t=M as above. Then the single-root alternative and short steering give either an actual full-a shifted b progression or a high target-credit block funded by that initially neutral root. With a binary reserve use s=2 (R is odd); with an unused powered prime use that s. The high-target-credit branch remains unresolved: q-credit changes the source length and p-credit can land in a forbidden residue. In particular this does not imply all source periods, nor every individual b. Formal: PrimitiveDescendantSeed.marked_period_dichotomy.

Exploration only: a complete rank≤2 atomic stock search for F=108 found no bank of p17-credit 2 and q101-credit 0; direct H sieve through 30,000,000 likewise found none. F=1842 and 5220 have p-credit1 banks. These are not generic obstructions; no claim of negative beyond the explicitly searched class. They motivated replacing fixed palette enlargement with the descending-root structural argument. The existing 17^8·101 rank-four witness and rank≤2 negative certificate are unchanged.


## 4. Stronger bound and concrete all-a examples (follow-up, same run)

The factorial bound can be replaced by C_0=0, C_{i+1}=max(p,q,2,C_i)^{max(K,M,i+1)(i+3)}: if r+1 has at least i+1 eligible distinct prime factors, take their squarefree product alongside r, which is paid and supplies at least i+1 binary credits. Otherwise r+1 has at most i+3 prime factors in total (three excluded targets 2,p,q plus at most i eligible children), with bounded bases and exponents as before. Thus the large-root alternative holds with C_t in place of B_t. This is much smaller (power recurrence, not factorial recurrence). CompactDescendantReserve also propagates it to the short-budget and marked-index dichotomies; all three theorems checked.

For p=17,q=101, exact positive search gave three particularly inexpensive entire receiver towers. H=524160=2^7·3²·5·7·13 has D(H)=4, σ(H)=2227680. H=297600=2^7·3·5²·31 has D(H)=5, σ(H)=1011840. H=2678400=2^7·3³·5²·31 has D(H)=9, σ(H)=10118400. All have v_17 σ(H)=1 and v_101 σ(H)=0. Their debts divide G_101(4), G_101(5), G_101(6) respectively. With the alternative H=1, the two-mode criterion proves D(m)=17^a101^b for all a,b>0 whenever 4,5,or 6 divides b+1 (SmallStock17101.three_strips, Lean). This is not full two-prime coverage. The positive search through 50 million does not exclude larger or more coupled banks.

## 5. Additive source-charge menus (local Lean, conditional)

For any d>0, if two sets A',B'⊆Z/d have |A'|+|B'|>d, then every residue z is x+y with x∈A',y∈B': A' and z−B' must intersect. Therefore suppose F0·FA·FB divides G_q(d). U,V are blocks paid by F0 with equal q-credit and adjacent p-credits; A and B are menus of positive blocks paid by FA and FB, all avoiding p,q, cross-coprime and coprime to U,V. If the sets of q-credit residues from A and B have total cardinality>d, choose H∈A,J∈B with q-credit sum congruent to −b−1−v_qσ(U) modulo d. Then UHJ and VHJ are both paid by G_q(b+c+1), with the same q-credit c and adjacent p-credits. One steers away from the return gate, proving all a,b>0. Lean AdditiveFundingMenu.full_from_two_menus.

This is a genuine exact sufficient condition with no restrictions on the magnitudes of the q-credits, but existence of such menus is unproved. A positive-only sieve for 17,101, d=2..9, H≤50,000,000 found multiple neutral p-credit banks but no q-credit bank. This is not a negative theorem; it motivates looking for source charge via coupled, adaptive stock rather than just small fixed grids.

## 6. Pooled source periods

Replace the funding hypothesis by F0 FA FB | G_p(dp) G_q(dq). Instead of two steering modes, take a whole menu W paid by F0: every mode has common q-credit c0 and its p-credit ranges over all residues modulo lcm(dp,g), with g≥2 the exact q-return gate of p, g∤dp. A,B are independent menus as in §5, now covering residues modulo dq. For arbitrary b the additive condition selects A,B so y=b+c with dq|y+1. Because W has constant q-credit, y is independent of the W choice. Select W so x=a+v_p G_q(y+1)+v_pσ(H) satisfies x+1≡dp mod lcm(dp,g). Then dp|x+1 and g∤x+1. Both periods now hold simultaneously, so the combined bank is funded by G_p(x+1)G_q(y+1); the valuation ledger proves D(p^x q^y H)=p^a q^b. No individual source needs to pay any single block. Lean PooledAdditiveMenu.full_from_pooled_menus. This exact finite-menu existence criterion addresses source/receiver coupling, but does not assert the requisite menus always exist.
