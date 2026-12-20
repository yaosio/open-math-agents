import OMAReductions.R_oeis_a162657_R1_H1_R1

-- Reduction oeis-a162657.R1.H1.R1.H1.R1 of step oeis-a162657.R1.H1.R1.H1
-- Credit: @yaosio

/-!
# Trading prime divisors of a geometric sum for powers of two

Write G(x,L) = sigma(x^(L-1)). Let D be four times the radical of n,
M = D!, and let q be an odd prime dividing n. Pick a prime r > D and
a prime h dividing 2^r - 1. Then the order of 2 modulo h is r and h > D.

H1 allows an error of k powers of two. The following construction explains
its bound. Use the helper h with length F = M times the product of p^u_p
over odd target primes p, with u_q = j and all other u_p < M. Thus
F <= E = M q^j D^M. By lifting the exponent, G(h,F) contributes
v_p(G(h,M)) + u_p at each such p and a fixed c = v_2(G(h,M)) at 2.
Use q with exponent e as in H1. Choose k modulo M r h^E so that
T = v_2(n) + 1 + v_2(G(q,e+1)) + c + k is 1 modulo M and 0 modulo r h^E.
The second condition pays for h^(F-1) from G(2,T). The first makes
G(2,T) coprime to all odd target primes. At each odd p other than q use
length v_p(n) + 1 + v_p(G(q,e+1)) + v_p(G(h,M)) + u_p, choosing u_p
to make it 1 modulo M. These geometric sums are coprime to 2n.

H2 concerns just one geometric sum. For each divisor d of (e+1)/D,
a primitive prime divisor of q^(Dd)-1 has order Dd, so is 1 modulo D.
There are no Zsigmondy exceptions since 4 divides D. Discard h if present
and choose k distinct remaining primes. Their product R is coprime to m.
Each prime s contributes exactly one 2 and (s+1)/2 is coprime to n.

The lemma below proves the cancellation even when R is composite.
H3 is the remaining case. For fixed support, in each residue class of
v_q(n) modulo D one can choose j in [0,D) to make D divide e+1.
Trying j, j+D, ... forces bounded divisor counts on arbitrarily long
blocks of consecutive integers, with bounds depending on block length
and support. The bounds are large and do not rule out small exponents.
-/

namespace OMA.R_oeis_a162657_R1_H1_R1_H1_R1

open ArithmeticFunction

theorem cancel_factor {n m k u R z : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hR : 0 < R)
    (hbase : sigma 1 m * n * 2^k = m * u) (hu : Nat.Coprime u n)
    (hd : R ∣ sigma 1 m) (hc : Nat.Coprime R m)
    (hs : sigma 1 R = 2^k * z) (hz : Nat.Coprime z n) :
    (((sigma 1 (m * R) : ℕ) : ℚ) / ((m * R : ℕ) : ℚ)).den = n := by
  have hru : R ∣ u := by
    apply hc.dvd_of_dvd_mul_left
    rw [← hbase]
    exact Nat.dvd_trans (Nat.dvd_trans hd (Nat.dvd_mul_right _ n)) (Nat.dvd_mul_right _ _)
  obtain ⟨w, hw⟩ := hru
  have hwn : Nat.Coprime w n :=
    hu.coprime_dvd_left (show w ∣ u by rw [hw]; exact Nat.dvd_mul_left _ _)
  rw [sigma_one_apply]
  refine OMA.R_oeis_a162657_R1.den_of _ n (w * z) (Nat.mul_pos hm hR) hn ?_
    (Nat.coprime_mul_iff_left.mpr ⟨hwn, hz⟩)
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc.symm, hs]
  calc
    sigma 1 m * (2^k * z) * n = sigma 1 m * n * 2^k * z := by ac_rfl
    _ = w * z * (m * R) := by rw [hbase, hw]; ac_rfl

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 3 ≤ n.primeFactors.card →
  let D := 4 * n.primeFactors.prod (fun p => p)
  let M := D.factorial
  ∀ q r h j : ℕ, q.Prime → 2 < q → q ∣ n → r.Prime → D < r →
    h.Prime → h ∣ 2^r - 1 →
    let e := n.factorization q + (sigma 1 (h^(M-1))).factorization q + j
    let B := M * r * h^(M * q^j * D^M)
    D ∣ e+1 →
    ∃ m k u v : ℕ, 0 < m ∧ k < B ∧ m ∣ (2*n*h)^v ∧
      sigma 1 (q^e) ∣ sigma 1 m ∧
      sigma 1 m * n * 2^k = m * u ∧ Nat.Coprime u n

def H2 : Prop :=
  ∀ n q h e m k v : ℕ, 0 < n → q.Prime → 2 < q → h.Prime →
    0 < m → m ∣ (2*n*h)^v →
    let D := 4 * n.primeFactors.prod (fun p => p)
    D ∣ e+1 → k < ((e+1)/D).divisors.card →
    ∃ R z : ℕ, 0 < R ∧ R ∣ sigma 1 (q^e) ∧ Nat.Coprime R m ∧
      sigma 1 R = 2^k * z ∧ Nat.Coprime z n

def H3 : Prop :=
  ∀ n : ℕ, 0 < n → 3 ≤ n.primeFactors.card →
  let D := 4 * n.primeFactors.prod (fun p => p)
  let M := D.factorial
  (∀ q r h j : ℕ, q.Prime → 2 < q → q ∣ n → r.Prime → D < r →
    h.Prime → h ∣ 2^r - 1 →
    let e := n.factorization q + (sigma 1 (h^(M-1))).factorization q + j
    let B := M * r * h^(M * q^j * D^M)
    D ∣ e+1 → ((e+1)/D).divisors.card < B) →
  ∃ m : ℕ, 0 < m ∧ (((sigma 1 m : ℕ) : ℚ) / (m : ℚ)).den = n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a162657_R1_H1_R1.H1 := by
  intro base supply sparse n hn hncard
  by_contra missing
  apply missing
  apply sparse n hn hncard
  intro q r h j hq hodd hqn hr hdr hh hhr e B hD
  obtain ⟨m, k, u, v, hm, hk, hmv, hd, heq, hu⟩ :=
    base n hn hncard q r h j hq hodd hqn hr hdr hh hhr hD
  by_contra hsmall
  have hcount := Nat.lt_of_lt_of_le hk (Nat.le_of_not_gt hsmall)
  obtain ⟨R, z, hR, hdiv, hc, hs, hz⟩ :=
    supply n q h e m k v hn hq hodd hh hm hmv hD hcount
  exact missing ⟨m * R, Nat.mul_pos hm hR,
    cancel_factor hn hm hR heq hu (Nat.dvd_trans hdiv hd) hc hs hz⟩

end OMA.R_oeis_a162657_R1_H1_R1_H1_R1
