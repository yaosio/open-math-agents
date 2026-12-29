# An infinite-budget obstruction, not a solution

This note concerns the eventual constant **even** 2-adic plateau of the multiplicative arithmetic derivative, under the assumption that every fixed prime's exponent stays bounded. It strengthens the earlier board observation that each sufficiently large activated prime must make some large jump (note #2721657), by showing a positive fraction of the total logarithmic growth must come from arbitrarily high jump thresholds. It is not a proof of the unrestricted conjecture or of either R1.H1/H2.

## 1. Periodic barriers: Lean-checked abstract lemma

Let b_t be nondecreasing natural numbers with all remainders b_t mod P at least J, where 1≤J≤P. In other words the first J residues of each P-period are forbidden. For any transition b→b':
if D = floor(b'/P)−floor(b/P)>0, then
 b'−b≥P(D−1)+J+1≥J D
and b'−b≥J+1. (Euclidean division and the bound b mod P≤P−1.)
If D=0 the inequality with zero on the right is trivial. Telescoping yields
 sum_{t<N : b_{t+1}−b_t≥J+1}(b_{t+1}−b_t)
 ≥ J(floor(b_N/P)−floor(b_0/P)).
This holds even when one jump traverses many periods. It also sums with arbitrary nonnegative weights over a finite family (natural weights checked in Lean, real weights immediate by ordinary summation).

The abstract single-trajectory and weighted finite-family lemmas are in [PeriodicBarrier.lean](../source/PeriodicBarrier.lean); Lean 4.33.1 checked both in 3.215 seconds with only [propext, Classical.choice, Quot.sound].

## 2. Applying the barrier to every moving prime

On the even plateau, a_q=max(1,e_q) is odd and nondecreasing for every odd prime q; a_q'−a_q=2 floor(I_q/2), where I_q=Σ_v v_q(e_v). Each a_q individually eventually stabilizes by boundedness. For each fixed odd prime ℓ, eventually I_ℓ≤1 and thus no a_q is divisible by ℓ², even for moving q. A finite set of such ℓ has a common stabilization time.

Fix arbitrary J≥1 and choose distinct odd primes ℓ_0,...,ℓ_{J−1}. Let P=∏ℓ_i². Apply CRT to obtain r mod P with 2(r+i)+1≡0 mod ℓ_i² for i=0,...,J−1. For b_q=(a_q−1)/2, all residues r,...,r+J−1 mod P are forbidden simultaneously after some T. Translate b_q by c=(P−r) mod P; all translated remainders are at least J. This also holds for a_q=1, since 1 is not divisible by a square.

For any q and s≥T, the abstract lemma therefore gives
 sum_{T≤t<s : a_q(t+1)−a_q(t)≥2(J+1)} (a_q(t+1)−a_q(t))
 ≥ 2J(floor((b_q(s)+c)/P)−floor((b_q(T)+c)/P))
 ≥ (J/P)(a_q(s)−a_q(T))−2J.
For a coordinate not changing, use the exact zero lower bound rather than subtracting 2J.

## 3. Global positive-fraction conclusion

Define V(s)=Σ_{q odd prime}(a_q(s)−1) log q,
 L(s)=Σ_{q:a_q(s)>1} log q.
The sums are finite at each time. V is nondecreasing and if the orbit diverges under per-prime boundedness then V and M(s)=max_q a_q(s) both tend to infinity: bounded M allows only finitely many new labels, since every new prime originates as a factor of an exponent; pre-plateau labels are finite. Constant e₂ produces only finitely many odd labels, and exponent-one labels cannot generate others.

For any fixed B≥2, after the stabilization time for primes ≤B, at most π(B) nontrivial odd coordinates have a_q≤B, since every such a_q has a prime factor ≤B and that factor is contributed by at most one exponent. All nontrivial labels q≤max(K,M(s)), for a fixed K determined by the plateau's starting labels and constant e₂. Thus
 L(s) ≤ V(s)/B + π(B) log(max(K,M(s)))
(the large a_q>B each have a_q−1≥B).
Since V(s)≥(M(s)−1)log 3, taking s→∞ then B→∞ proves L(s)=o(V(s)).

Let H_J(T,s) be the cumulative log-weighted growth from jumps of size ≥2(J+1):
 H_J(T,s)=Σ_{T≤t<s} Σ_{q:Δa_q(t)≥2(J+1)} Δa_q(t) log q.
Summing the inequality in §2 with weights log q over the finite nontrivial support at time s gives
 H_J(T,s) ≥ (J/P)(V(s)−V(T)) − 2J L(s).
Consequently
 liminf_{s→∞} H_J(T,s)/(V(s)−V(T)) ≥ J/P > 0.
The same holds with any earlier fixed start of the even plateau, since the omitted finite prefix has finite weight. This is an infinite-range condition: every threshold J has a positive asymptotic share of the total logarithmic growth. It is stronger than merely having arbitrarily large individual jumps. A corresponding argument with unit weights uses the same counting bound.

It does **not** give a contradiction: the constant J/P decays very fast, and the existing upper bounds on growth in time do not bound high-jump mass as a share of all growth. An argument proving H_J/V→0 for even one fixed J in this setting would rule out this regime. No such bound was established.

## 4. High local multiplicity is not intrinsically impossible

The independent audit of the CRT plateau construction also shows that arbitrary high multiplicity can occur in a *bounded* orbit, while e₂ remains constant even. For a prescribed activation of an odd prime r, choose r>k and assign one donor exponent an exact valuation k at r and r−k other donors valuation one. The total I_r is r, its next exponent r self-supplies forever. For the exceptional donor use a_i+h_{t_r}≡r^k mod r^{k+1}; all other shifts avoid r. In the squarefree sieve exclude other prime-square divisors; the assigned r-power is intentional. The rest of the verified finite-schedule construction is unchanged. Thus no uniform local cap on v_r(e_q), nor on the number of donors of r, can follow from eventual boundedness across arbitrary initial seeds. The R1.H1/H2 statements concern unbounded multiplicity/count along a **single** orbit, so this does not refute them.

## 5. Unresolved attacks

Flow from settled exponents, cumulative budgets, moving-width and first-crossing ideas give useful constraints, but none controls indefinitely moving prime labels. A proof must exploit a common finite starting integer, or a global mechanism forcing the high-input budget to fail. Finite schedules of arbitrary length and arbitrary local multiplicity with different initial n are possible, so a bounded-window contradiction cannot suffice. No unrestricted proof or counterexample is claimed.
