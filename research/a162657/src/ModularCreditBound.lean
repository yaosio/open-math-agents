import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
namespace ModularCreditBound

/-- For a squarefree helper r+1=p^a u, with u>1 and p not dividing u,
a source length a*t+b returning modulo r must obey r≤u^t. -/
theorem return_cofactor {p r a u t b : ℕ} (hp : p.Prime) (ha : 0<a)
    (hu : 2≤u) (hpu : ¬p∣u) (ht : 0<t) (hb : b<a)
    (hR : r+1=p^a*u) (hRet : p^(a*t+b) ≡ 1 [MOD r]) :
    r≤u^t := by
  by_contra! hP
  have hmod : p^a*u ≡ 1 [MOD r] := by
    rw [←hR]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl r)).add (Nat.ModEq.refl 1)
  have he : (p^a*u)^t*p^b=p^(a*t+b)*u^t := by rw [mul_pow,←pow_mul,pow_add];ring
  have hOne : (p^a*u)^t*p^b ≡ p^b [MOD r] := by
    simpa using (hmod.pow t).mul (Nat.ModEq.refl (p^b))
  rw [he] at hOne
  have hTwo : p^(a*t+b)*u^t ≡ u^t [MOD r] := by
    simpa using hRet.mul (Nat.ModEq.refl (u^t))
  have hEqMod := hOne.symm.trans hTwo
  have hPa : 2≤p^a := hp.two_le.trans (Nat.le_self_pow ha.ne' p)
  have hPr : p^a<r := by
    have h2 := Nat.mul_le_mul_left (p^a) hu
    omega
  have hsize : p^b<r := (Nat.pow_lt_pow_right hp.one_lt hb).trans hPr
  change p^b%r=u^t%r at hEqMod
  rw [Nat.mod_eq_of_lt hsize,Nat.mod_eq_of_lt hP] at hEqMod
  by_cases hz : b=0
  · rw [hz,pow_zero] at hEqMod
    have hh : 1<u^t := one_lt_pow₀ (by omega : 1<u) ht.ne'
    omega
  · have hd : p∣p^b := by simpa only [pow_one] using pow_dvd_pow p (by omega : 1≤b)
    rw [hEqMod] at hd
    exact hpu (hp.dvd_of_dvd_pow hd)

/-- Quadratic charge inequality without real logarithms, no upper
bound on helper size, and with arbitrary (not necessarily prime) cofactor. -/
theorem quadratic_return {p r a u t b : ℕ} (hp : p.Prime) (ha : 0<a)
    (hu : 2≤u) (hpu : ¬p∣u) (ht : 0<t) (hb : b<a)
    (hR : r+1=p^a*u) (hRet : p^(a*t+b) ≡ 1 [MOD r]) :
    p^(a*a)<u^(a*t+b) := by
  have hbound := return_cofactor hp ha hu hpu ht hb hR hRet
  have hPa : 2≤p^a := hp.two_le.trans (Nat.le_self_pow ha.ne' p)
  have hPr : p^a<r := by
    have h2 := Nat.mul_le_mul_left (p^a) hu
    omega
  calc
    p^(a*a) = (p^a)^a := by rw [pow_mul]
    _ < (u^t)^a := Nat.pow_lt_pow_left (hPr.trans_le hbound) ha.ne'
    _ = u^(a*t) := by rw [←pow_mul,mul_comm t a]
    _ ≤ u^(a*t+b) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)

#print axioms return_cofactor
#print axioms quadratic_return
end ModularCreditBound
