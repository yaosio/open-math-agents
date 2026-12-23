import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
namespace BinaryStockCharge

/-- A non-pure squarefree coupon r+1=2^a*w cannot receive its debt
from a binary row of length a*t+b, b<a, when the residual cofactor
power is smaller than r. This is an exact modular obstruction. -/
theorem nonpure_return {r a w t b : ℕ} (hr : 1<r) (ha : 0<a)
    (hw : Odd w) (hw3 : 3≤w) (ht : 0<t) (hb : b<a)
    (hR : r+1=2^a*w) (hP : w^t<r)
    (hRet : 2^(a*t+b) ≡ 1 [MOD r]) : False := by
  have hmod : 2^a*w ≡ 1 [MOD r] := by
    rw [←hR]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl r)).add (Nat.ModEq.refl 1) |>.trans (Nat.ModEq.refl 1)
  have he : (2^a*w)^t*2^b=2^(a*t+b)*w^t := by rw [mul_pow,←pow_mul,pow_add];ring
  have hOne : (2^a*w)^t*2^b ≡ 2^b [MOD r] := by
    simpa using (hmod.pow t).mul (Nat.ModEq.refl (2^b))
  rw [he] at hOne
  have hTwo : 2^(a*t+b)*w^t ≡ w^t [MOD r] := by
    simpa using hRet.mul (Nat.ModEq.refl (w^t))
  have hEqMod := hOne.symm.trans hTwo
  have hsize : 2^b<r := by
    have hPow : 2^b<2^a := Nat.pow_lt_pow_right (by decide : 1<2) hb
    have hR2 : 2^a≤r := by
      have hu : 2^a≤2^a*w := Nat.le_mul_of_pos_right _ (by omega)
      have hh : 2^a*2≤2^a*w := Nat.mul_le_mul_left _ (by omega)
      have hp : 0<2^a := by positivity
      omega
    exact hPow.trans_le hR2
  change 2^b%r=w^t%r at hEqMod
  rw [Nat.mod_eq_of_lt hsize,Nat.mod_eq_of_lt hP] at hEqMod
  by_cases hb0 : b=0
  · rw [hb0,pow_zero] at hEqMod
    have hwgt : 1<w^t := one_lt_pow₀ (by omega : 1<w) ht.ne'
    omega
  · have heven : Even (2^b) := by
      apply even_iff_two_dvd.mpr
      simpa only [pow_one] using (pow_dvd_pow 2 (by omega : 1≤b))
    obtain ⟨k,hk⟩ := (hw.pow : Odd (w^t))
    obtain ⟨l,hl⟩ := heven
    omega

#print axioms nonpure_return
end BinaryStockCharge
