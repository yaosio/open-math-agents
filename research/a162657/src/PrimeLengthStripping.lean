import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
namespace PrimeLengthStripping
open Finset ArithmeticFunction
abbrev sig := ArithmeticFunction.sigma 1
def D (m : ℕ) : ℕ := m / m.gcd (sig m)
def G (p L : ℕ) : ℕ := ∑ i ∈ range L, p^i

theorem den_of_coprime {U D : ℕ} (hD : 0<D) (h : D.Coprime U) :
    ((U:ℚ)/(D:ℚ)).den=D := by
  have he : mkRat (U:ℤ) D = (U:ℚ)/(D:ℚ) := by simp [Rat.mkRat_eq_div]
  rw [←he, Rat.den_mkRat]
  simp [Nat.ne_of_gt hD,h.gcd_eq_one]

theorem den_gcd {m U : ℕ} (hm : 0<m) :
    ((U:ℚ)/(m:ℚ)).den = m/m.gcd U := by
  let g := m.gcd U
  let N := m/g
  let V := U/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hm
  have hm' : g*N=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m U)
  have hu' : g*V=U := Nat.mul_div_cancel' (Nat.gcd_dvd_right m U)
  have hN : 0<N := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,mul_zero] at hm'
    exact (Nat.ne_of_gt hm) hm'.symm
  have hcast : (g:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
  have heq : ((U:ℚ)/(m:ℚ))=(V:ℚ)/(N:ℚ) := by
    have h1 : (g:ℚ)*(N:ℚ)=(m:ℚ) := by exact_mod_cast hm'
    have h2 : (g:ℚ)*(V:ℚ)=(U:ℚ) := by exact_mod_cast hu'
    rw [←h1,←h2,mul_div_mul_left _ _ hcast]
  rw [heq,den_of_coprime hN (Nat.coprime_div_gcd_div_gcd hg)]

theorem main_denominator_eq {m : ℕ} (hm : 0<m) :
    (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)).den = D m := by
  rw [←ArithmeticFunction.sigma_one_apply,den_gcd hm]
  rfl
#print axioms main_denominator_eq

theorem small_prime_avoided {p r L : ℕ} (hr : r.Prime)
    (hL : 0<L) (hAvoid : ∀ s : ℕ, s.Prime → s≤r → ¬s∣L) :
    ¬r∣G p L := by
  let : Fact r.Prime := ⟨hr⟩
  intro hd
  let z : ZMod r := p
  have hcast : (↑(G p L) : ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have he : (∑ i ∈ range L,z^i)=0 := by
    simpa [G,z,Nat.cast_sum,Nat.cast_pow] using hcast
  have hpow : z^L=1 := by
    have hh := geom_sum_mul z L
    rw [he,zero_mul] at hh
    exact sub_eq_zero.mp hh.symm
  have hz : z≠0 := by
    intro h
    rw [h,zero_pow hL.ne'] at hpow
    exact zero_ne_one hpow
  have horderL := orderOf_dvd_of_pow_eq_one hpow
  have horderR := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
  have ho : orderOf z=1 := by
    by_contra hn
    obtain ⟨s,hs,hsD⟩ := Nat.exists_prime_and_dvd hn
    have hsr : s≤r := by
      have hle := Nat.le_of_dvd (by have := hr.two_le;omega : 0<r-1) (hsD.trans horderR)
      omega
    exact hAvoid s hs hsr (hsD.trans horderL)
  have hz1 := orderOf_eq_one_iff.mp ho
  rw [hz1] at he
  simp at he
  exact hAvoid r hr le_rfl ((ZMod.natCast_eq_zero_iff L r).mp he)

theorem rough_coprime {p L u : ℕ} (hL : 0<L)
    (hAvoid : ∀ r, r.Prime → r∣u → ∀ s, s.Prime → s≤r → ¬s∣L) :
    u.Coprime (G p L) := by
  by_contra hc
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hc
  have hru := hd.trans (Nat.gcd_dvd_left _ _)
  have hrG := hd.trans (Nat.gcd_dvd_right _ _)
  exact small_prime_avoided hr hL (hAvoid r hr hru) hrG

theorem gcd_exact {n k : ℕ} (hN : 0<n) (hK : 0<k) :
    D (n*k)=n ↔ (n*k).gcd (sig (n*k))=k := by
  constructor
  · intro hd
    have he := Nat.div_mul_cancel (Nat.gcd_dvd_left (n*k) (sig (n*k)))
    change D (n*k) * (n*k).gcd (sig (n*k)) = n*k at he
    rw [hd] at he
    exact Nat.mul_left_cancel hN he
  · intro hg
    simp [D,hg,Nat.mul_div_cancel n hK]

theorem isolated_gcd {u v : ℕ} (hUV : u.Coprime v)
    (hU : u.Coprime (sig v)) (hV : v.Coprime (sig v)) :
    (u*v).gcd (sig (u*v)) = u.gcd (sig u) * v.gcd (sig u) := by
  rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
    ArithmeticFunction.isMultiplicative_sigma hUV,
    Nat.gcd_comm (u*v), hUV.gcd_mul]
  rw [hU.symm.gcd_mul_right_cancel (sig u),hV.symm.gcd_mul_right_cancel (sig u)]
  rw [Nat.gcd_comm (sig u) u,Nat.gcd_comm (sig u) v]

/-- Exact reversible extension at a fixed multiplier, assuming a quiet new factor. -/
theorem isolated_extension {n k v : ℕ} (hN : 0<n) (hK : 0<k) (hV : 0<v)
    (hUV : (n*k).Coprime v) (hU : (n*k).Coprime (sig v))
    (hVV : v.Coprime (sig v)) :
    D (n*v*k)=n*v ↔ D (n*k)=n ∧ v.Coprime (sig (n*k)) := by
  have hKq : k.Coprime v := hUV.coprime_dvd_left (dvd_mul_left k n)
  have hIso := isolated_gcd hUV hU hVV
  have he : n*v*k=n*k*v := by ring
  rw [gcd_exact (Nat.mul_pos hN hV) hK,he,hIso,gcd_exact hN hK]
  constructor
  · intro h
    have hd : v.gcd (sig (n*k))∣k := ⟨_,h.symm.trans (mul_comm _ _)⟩
    have hc : (v.gcd (sig (n*k))).Coprime k :=
      hKq.symm.coprime_dvd_left (Nat.gcd_dvd_left _ _)
    have one : v.gcd (sig (n*k))=1 := Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd (dvd_refl _) hd)
    rw [one,mul_one] at h
    exact ⟨h,one⟩
  · rintro ⟨h,hc⟩
    rw [h,hc.gcd_eq_one,mul_one]

/-- All prime divisors of sigma(q^e) are at least the smallest prime
divisor of e+1. Combined with the exact extension lemma, this gives
reversibility uniformly in all bounded multipliers. -/
theorem rough_length_extension {n k q e : ℕ} (hN : 0<n) (hK : 0<k)
    (hq : q.Prime) (hqU : q.Coprime (n*k))
    (hAvoid : ∀ r, r.Prime → r∣n*k → ∀ s, s.Prime → s≤r → ¬s∣(e+1)) :
    D (n*q^e*k)=n*q^e ↔ D (n*k)=n ∧ (q^e).Coprime (sig (n*k)) := by
  have hU : (n*k).Coprime (sig (q^e)) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
    exact rough_coprime (by omega) hAvoid
  have hqS : q.Coprime (sig (q^e)) := by
    apply hq.coprime_iff_not_dvd.mpr
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
    intro hd
    let : Fact q.Prime := ⟨hq⟩
    have hh := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    push_cast at hh
    simp at hh
  exact isolated_extension hN hK (pow_pos hq.pos _) (hqU.symm.pow_right e)
    hU (hqS.pow_left e)

theorem prime_length_extension {n k q ell : ℕ} (hN : 0<n) (hK : 0<k)
    (hq : q.Prime) (hl : ell.Prime) (hqU : q.Coprime (n*k))
    (hBound : ∀ r, r.Prime → r∣n*k → r<ell) :
    D (n*q^(ell-1)*k)=n*q^(ell-1) ↔ D (n*k)=n ∧ (q^(ell-1)).Coprime (sig (n*k)) := by
  apply rough_length_extension hN hK hq hqU
  intro r hr hd s hs hsr hsd
  rw [Nat.sub_add_cancel hl.one_le] at hsd
  rcases hl.eq_one_or_self_of_dvd s hsd with h|h
  · exact hs.ne_one h
  · have := hBound r hr hd
    omega

/-- No internal assumption on the appended block is needed for the reverse
direction: a full denominator on that block forces its own cancellation
to be zero. -/
theorem block_extension {n k V : ℕ} (hN : 0<n) (hK : 0<k) (hV : 0<V)
    (hUV : (n*k).Coprime V) (hU : (n*k).Coprime (sig V)) :
    D (n*V*k)=n*V ↔ D (n*k)=n ∧ V.Coprime (sig (n*k)) ∧ V.Coprime (sig V) := by
  have hKq : k.Coprime V := hUV.coprime_dvd_left (dvd_mul_left k n)
  have hIso : (n*k*V).gcd (sig (n*k*V)) =
      (n*k).gcd (sig (n*k)) * V.gcd (sig (n*k)*sig V) := by
    rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_sigma hUV,
      Nat.gcd_comm (n*k*V),hUV.gcd_mul,
      hU.symm.gcd_mul_right_cancel (sig (n*k)),
      Nat.gcd_comm (sig (n*k)) (n*k),Nat.gcd_comm (sig (n*k)*sig V) V]
  have he : n*V*k=n*k*V := by ring
  rw [gcd_exact (Nat.mul_pos hN hV) hK,he,hIso,gcd_exact hN hK]
  constructor
  · intro h
    have hd : V.gcd (sig (n*k)*sig V)∣k := ⟨_,h.symm.trans (mul_comm _ _)⟩
    have hc : (V.gcd (sig (n*k)*sig V)).Coprime k :=
      hKq.symm.coprime_dvd_left (Nat.gcd_dvd_left _ _)
    have one : V.Coprime (sig (n*k)*sig V) :=
      Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd (dvd_refl _) hd)
    rw [one.gcd_eq_one,mul_one] at h
    exact ⟨h,one.coprime_dvd_right (dvd_mul_right _ _),one.coprime_dvd_right (dvd_mul_left _ _)⟩
  · rintro ⟨h,h1,h2⟩
    rw [h,(h1.mul_right h2).gcd_eq_one,mul_one]

/-- A counterexample to the base problem has no witness with multiplier
below both the fresh prime and the new prime length. The old target's
prime factors, not its numerical size, must be smaller than ell. -/
theorem bounded_prime_length_strip {n k q ell : ℕ} (hN : 0<n) (hK : 0<k)
    (hq : q.Prime) (hl : ell.Prime) (hqN : ¬q∣n)
    (hkq : k<q) (hkl : k<ell)
    (hBound : ∀ r, r.Prime → r∣n → r<ell)
    (hD : D (n*q^(ell-1)*k)=n*q^(ell-1)) : D (n*k)=n := by
  have hqU : q.Coprime (n*k) := hq.coprime_iff_not_dvd.mpr (fun h => by
    rcases hq.dvd_mul.mp h with h|h
    · exact hqN h
    · exact (not_le_of_gt hkq) (Nat.le_of_dvd hK h))
  have hB (r : ℕ) (hr : r.Prime) (hrU : r∣n*k) : r<ell := by
    rcases hr.dvd_mul.mp hrU with h|h
    · exact hBound r hr h
    · exact (Nat.le_of_dvd hK h).trans_lt hkl
  exact ((prime_length_extension hN hK hq hl hqU hB).mp hD).1

/-- For every finite cutoff K the complete multiplier table is unchanged
by a sufficiently large fresh prime and rough prime length. -/
theorem bounded_table {n K q ell : ℕ} (hN : 0<n)
    (hq : q.Prime) (hl : ell.Prime) (hqN : ¬q∣n)
    (hKq : K<q) (hKl : K<ell)
    (hBound : ∀ r, r.Prime → r∣n → r<ell)
    (hSigma : ∀ k, 0<k → k≤K → ¬q∣sig (n*k)) :
    ∀ k, 0<k → k≤K →
      (D (n*q^(ell-1)*k)=n*q^(ell-1) ↔ D (n*k)=n) := by
  intro k hk hkK
  constructor
  · exact bounded_prime_length_strip hN hk hq hl hqN (hkK.trans_lt hKq) (hkK.trans_lt hKl) hBound
  · intro hd
    have hqU : q.Coprime (n*k) := hq.coprime_iff_not_dvd.mpr (fun h => by
      rcases hq.dvd_mul.mp h with h|h
      · exact hqN h
      · exact (not_le_of_gt (hkK.trans_lt hKq)) (Nat.le_of_dvd hk h))
    have hB (r : ℕ) (hr : r.Prime) (hrU : r∣n*k) : r<ell := by
      rcases hr.dvd_mul.mp hrU with h|h
      · exact hBound r hr h
      · exact (Nat.le_of_dvd hk h).trans_lt (hkK.trans_lt hKl)
    exact (prime_length_extension hN hk hq hl hqU hB).mpr
      ⟨hd,(hq.coprime_iff_not_dvd.mpr (hSigma k hk hkK)).pow_left _⟩

#print axioms block_extension
#print axioms bounded_prime_length_strip
#print axioms bounded_table

#print axioms prime_length_extension
#print axioms small_prime_avoided
end PrimeLengthStripping
