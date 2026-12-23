-- Historical OddLayerNeutral.neutral_of_order_twice_odd, imported with a smaller dependency set.
import UniversalBinaryShift
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace TernaryNeutralSupply
open Phase19 ChargeArithmetic PeriodicAdjoin DenominatorGrid

/-- If the source is 3 modulo 4, every odd primitive donor of
order twice an odd number is source-neutral. This applies to all
odd cyclotomic layers, not just binary layers. -/
theorem neutral_of_order_twice_odd {q r k : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq4 : q%4=3) (hr2 : r≠2) (hne : q≠r) (hk : Odd k)
    (hO : orderOf (q:ZMod r)=2*k) : ¬q∣r+1 := by
  intro hd
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact r.Prime := ⟨hr⟩
  have hq2 : q≠2 := by omega
  have hrOdd := hr.odd_of_ne_two hr2
  have hh : r%2=1 := Nat.odd_iff.mp hrOdd
  have hMod : (r:ℤ)%(q:ℤ)=(-1:ℤ)%(q:ℤ) := by
    obtain ⟨a,ha⟩ := hd
    have he : (r:ℤ)+1=(q:ℤ)*(a:ℤ) := by exact_mod_cast ha
    rw [show (r:ℤ)=(-1:ℤ)+(q:ℤ)*(a:ℤ) by linarith]
    simp [Int.add_emod]
  have hLeg : legendreSym q (r:ℤ)=-1 := by
    calc
      legendreSym q (r:ℤ)=legendreSym q ((r:ℤ)%(q:ℤ)) := legendreSym.mod _ _
      _ = legendreSym q ((-1:ℤ)%(q:ℤ)) := by rw [hMod]
      _ = legendreSym q (-1) := (legendreSym.mod _ _).symm
      _ = -1 := by rw [legendreSym.at_neg_one hq2,ZMod.χ₄_nat_three_mod_four hq4]
  have hNZ : (q:ZMod r)≠0 := by
    intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq hr hq).mp
      ((ZMod.natCast_eq_zero_iff q r).mp h)).symm
  have hOrdD := ZMod.orderOf_dvd_card_sub_one hNZ
  rw [hO] at hOrdD
  rcases Nat.odd_mod_four_iff.mp hh with h4|h4
  · have hS : legendreSym r (q:ℤ)=-1 :=
      (legendreSym.quadratic_reciprocity_one_mod_four h4 hq2).symm.trans hLeg
    have hPow := (legendreSym.eq_pow r (q:ℤ)).symm
    rw [hS] at hPow
    have hPow' : (q:ZMod r)^(r/2)=(-1:ZMod r) := by exact_mod_cast hPow
    obtain ⟨t,ht⟩ := hOrdD
    have htE : Even t := by
      have hkodd := Nat.odd_iff.mp hk
      have he : (2*k*t)%4=0 := by omega
      rw [Nat.mul_assoc,Nat.mul_mod (2:ℕ)] at he
      have ht2 := Nat.mod_lt t (by decide : 0<2)
      have hkt : (k*t)%2=0 := by omega
      rw [Nat.mul_mod,hkodd,one_mul] at hkt
      have h : t%2=0 := by omega
      exact Nat.even_iff.mpr h
    obtain ⟨u,hu⟩ := htE
    have hD : 2*k∣r/2 := by
      refine ⟨u,?_⟩
      rw [show t=u+u by simpa [two_mul] using hu] at ht
      have he : 2*k*(u+u)=2*(2*k*u) := by ring
      rw [he] at ht
      omega
    have hOne : (q:ZMod r)^(r/2)=1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hO.symm ▸ hD)
    let _ : Fact (2<r) := ⟨by have := hr.two_le; omega⟩
    exact ZMod.neg_one_ne_one (hPow'.symm.trans hOne)
  · have hS : legendreSym r (q:ℤ)=1 := by
      rw [legendreSym.quadratic_reciprocity_three_mod_four hq4 h4,hLeg]
      norm_num
    have hPow := (legendreSym.eq_pow r (q:ℤ)).symm
    rw [hS] at hPow
    have hOne : (q:ZMod r)^(r/2)=1 := by exact_mod_cast hPow
    have hd := orderOf_dvd_of_pow_eq_one hOne
    rw [hO] at hd
    have he : (2:ℕ)∣r/2 := (dvd_mul_right 2 k).trans hd
    have hz := Nat.mod_eq_zero_of_dvd he
    omega

#print axioms neutral_of_order_twice_odd
end TernaryNeutralSupply
