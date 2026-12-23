# Uniform two-prime phase theorem before the first high valuation jump

Let D(m)=m/gcd(m,σ(m)), G_s(L)=1+s+...+s^(L−1), and v_r the r-adic valuation. Fix distinct odd primes p<q, with least geometric return lengths d,e characterized by p|G_q(L) iff d|L, q|G_p(L) iff e|L. Set c=v_p(G_q(d))>0, f=v_q(G_p(e))>0. These are exact integers; no unit-charge assumption is made.

For fixed a,b>0 and auxiliary incoming credits j,k≥0, the target ledger is
x=a+j+v_p G_q(y+1), y=b+k+v_q G_p(x+1).
Assume a+1+c+j+2≤q*e and b+1+f+k+2≤p*d. These ceilings are before the first return multiplier divisible by the receiving prime. **Every possible solution**, not just a particular bounded search, has intrinsic credits u∈{0,c}, w∈{0,f}. Indeed if u>c, LTE and p*v_p(t)≤t give pd(u−c)≤y+1; the cap forces w>f. Similarly w>f forces u>c. With U=u−c,W=w−f positive, pdU+2≤pd+W and qeW+2≤qe+U imply W≥U+1 and U≥W+1, impossible. Consequently only four cores (x,y)=(a+j+u,b+k+w) need be checked. Any one is an exact ledger solution iff d|(b+k+w+1) ⇔ u=c and e|(a+j+u+1) ⇔ w=f; LTE gives exactly the base charge on these short return multiples.

## Unconditional actual denominators

Take j=k=0. For all targets in the above box, a target-only witness p^x q^y exists exactly when e|c, or d|f, or BOTH bad phase conditions fail:
- d|(b+1) and e|(a+c+1);
- e|(a+1) and d|(b+f+1).

If neither opposite gate divides the base charge, these are exactly two disjoint residue pairs mod (e,d). Every full e-by-d block inside this box therefore has exactly ed−2 attained targets using just p,q, and two targets requiring at least one outside prime if they are attained at all. This is uniform in the primes, not a catalogue of fixed pairs. It makes no claim that those two exceptional classes are unattainable with other primes, and does not cover arbitrary high exponent lengths. Lean: WidePairBox.all_base_carries, two_bad_phases. In the first gate box, for 0<c<e and 0<f<d, this specializes to precisely the two possible exceptional targets (a+c+1=e,b+1=d), (a+1=e,b+f+1=d); ShallowPairBox.first_box.

For the canonical target a=e−c−1>0,b=d−1, c>0, f>0, f<d, the exact credit rectangle j≤e, f+k≤d has precisely three impossible credit vectors at the target-ledger level: (j,k)=(0,0), (e,0), (c,d−f). All other vectors admit a target core. This does not guarantee that auxiliaries supplying those credits are funded. Lean: GeneralCanonicalCore.base_only, CanonicalCreditRectangle.exact_rectangle.

## Fixed arbitrary helper, exact criterion

Fix H>0 coprime to p*q, put j=v_p σ(H), k=v_q σ(H). At any x,y the actual denominator equals p^a q^b iff the target ledger holds AND D(H)|G_p(x+1)G_q(y+1). Under the first-jump ceilings this reduces to exactly four candidate cores, each requiring one debt divisibility check. No restriction on helper powers, cycles, number of helpers, or cofunding. Lean: PairFundedModes.funded_ledger, funded_four_modes.

## Variable source menus

If H_i are positive coprime auxiliaries with D(H_i)|G_q(b+v_q σ(H_i)+1), write j_i=v_p σ(H_i), k_i=v_q σ(H_i), u_i=v_p G_q(b+k_i+1). If the j_i residues modulo e are distinct and the number of distinct u_i residues is smaller than the number of helpers, some a+j_i+u_i+1 is not divisible by e for every a. Otherwise equality of two u_i residues would force equality of the corresponding j_i residues. The chosen core x=a+j_i+u_i,y=b+k_i is funded and has no reverse carry. In particular three distinct direct residues suffice if the intrinsic carries have just two possible values. This is a practical sufficient criterion for the previously known heterogeneous effective-residue switch, allowing source shifts and debts to differ. It applies without shallow caps if the stated menu exists. Lean: VariableShiftPigeonhole.avoid, source_strip, three_options.

Verification: all seven modules kernel-checked on Lean 4.33.1 with only propext, Classical.choice, Quot.sound. Independent script wide-pair-check.py tested 4,000 pair/core/zero-credit configurations (341 with nonunit base charges) and 435 fixed-H configurations, enumerating all target cores inside a separately derived linear cap and directly checking reported geometric valuations and gcd denominators. No sample is used as proof.

## Subsequent uniform dyadic source strip

Lean `UniversalBinaryShift.all_odd_pairs` strengthens the older binary-shift strip whose modulus involved lcm(p−1,q−1). Starting L=p−1 (Fermat), the p-credits of G_2(L),G_2(Lp),G_2(Lp²) are consecutive by LTE. The q-credit is zero until the first active length and then constant on subsequent p-multiples (p≠q). Thus some T∈{L,Lp} has identical q-credit k at T,Tp and consecutive p-credits. The two possible binary powers 2^(T−1),2^(Tp−1) therefore have common source exponent b+k and consecutive effective p-credits. One reverse gate is always quiet. If 2^(Tp−1)|(b+k+1), the odd q-row pays both binary debts. Consequently every odd prime pair p<q has an explicit source-exponent progression of modulus 2^(Tp−1)≤2^((p−1)p²−1) on which all a>0 are attained, independent of the size of q. This is an unconditional infinite-family theorem and a size improvement over the lcm construction, not every source exponent. The actual challenge remains paying the binary debt on the complementary classes. This module was kernel-checked separately after the consolidated public note; no additional public note was posted.
