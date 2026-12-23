import RevisitGeometricRewrite
namespace RevisitLockedGate
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformPoweredDescendantSteering
set_option maxHeartbeats 9000000

/-- For a fixed old row and residual, the entire locked-numerator
constraint is one exact divisibility gate. The period is a positive
divisor of the previous geometric length; this uses only strong
divisibility of geometric sums, not LTE casework. -/
theorem exists_locked_gate {p L Z:ℕ} (hp:p.Prime) (hL:0<L):
    ∃g:ℕ,0<g∧g∣L∧(∀k:ℕ,G p L∣Z*G p k↔g∣k):=by
  let P (k:ℕ):Prop:=0<k∧G p L∣Z*G p k
  have hP:∃k,P k:=⟨L,hL,dvd_mul_left _ _⟩
  let g:=Nat.find hP
  have hg:P g:=Nat.find_spec hP
  have hgate (k:ℕ):G p L∣Z*G p k↔g∣k:=by
    constructor
    · intro h
      by_cases hk:k=0
      · subst k;exact dvd_zero _
      let d:=Nat.gcd g k
      have hd:0<d:=Nat.gcd_pos_of_pos_left _ hg.1
      have hD:G p L∣Nat.gcd (Z*G p g) (Z*G p k):=Nat.dvd_gcd hg.2 h
      rw [Nat.gcd_mul_left,RevisitDivisorMove.geom_gcd hp.two_le] at hD
      have hPd:P d:=⟨hd,hD⟩
      have hMin:g≤d:=Nat.find_min' hP hPd
      have hLe:d≤g:=Nat.gcd_le_left _ hg.1
      have he:d=g:=Nat.le_antisymm hLe hMin
      rw [←he]
      exact Nat.gcd_dvd_right _ _
    · intro h
      have hSum:G p g∣G p k:=by obtain ⟨j,hj⟩:=h;rw [hj];exact period_funding (dvd_refl _)
      exact hg.2.trans (Nat.mul_dvd_mul_left Z hSum)
  exact ⟨g,hg.1,(hgate L).mp (dvd_mul_left _ _),hgate⟩

/-- All legal increments at one prime are precisely the multiples
of its locked period that can be paid from the prime's residual
valuation. The minimal possible positive increment is g. -/
theorem move_iff {p L Z g d:ℕ} (hp:p.Prime) (hL:0<L)
    (hgL:g∣L) (hGate:∀k:ℕ,G p L∣Z*G p k↔g∣k):
    p^d*G p L∣Z*G p (L+d) ↔ p^d∣Z∧g∣d:=by
  constructor
  · intro h
    have hD:p^d∣Z*G p (L+d):=(dvd_mul_right _ _).trans h
    have hC:(p^d).Coprime (G p (L+d)):=(RankThreeSaturationHigh.geom_coprime_pow hp (by omega:0<L+d)).symm
    have hpZ:p^d∣Z:=hC.dvd_of_dvd_mul_right hD
    have hOld:G p L∣Z*G p (L+d):=(dvd_mul_left _ _).trans h
    have hG:g∣L+d:=(hGate _).mp hOld
    have hDiv:=Nat.dvd_sub hG hgL
    exact ⟨hpZ,by simpa using hDiv⟩
  · rintro ⟨hPay,hDiv⟩
    have hOld:G p L∣Z*G p (L+d):=(hGate _).mpr (Nat.dvd_add hgL hDiv)
    have hC:(p^d).Coprime (G p L):=(RankThreeSaturationHigh.geom_coprime_pow hp hL).symm
    exact hC.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left hPay _) hOld

/-- Whether there is any positive move at p is a single comparison.
This is a local exact test, not a claim that a global path exists. -/
theorem any_move_iff {p L Z g:ℕ} (hp:p.Prime) (hL:0<L) (hZ:0<Z)
    (hg:0<g) (hgL:g∣L) (hGate:∀k:ℕ,G p L∣Z*G p k↔g∣k):
    (∃d:ℕ,0<d∧p^d*G p L∣Z*G p (L+d))↔g≤v p Z:=by
  constructor
  · rintro ⟨d,hd,h⟩
    obtain ⟨hPay,hDiv⟩:=(move_iff hp hL hgL hGate).mp h
    exact (Nat.le_of_dvd hd hDiv).trans ((hp.pow_dvd_iff_le_factorization hZ.ne').mp hPay)
  · intro h
    have hPay:p^g∣Z:=(hp.pow_dvd_iff_le_factorization hZ.ne').mpr h
    exact ⟨g,hg,(move_iff hp hL hgL hGate).mpr ⟨hPay,dvd_refl _⟩⟩

#print axioms exists_locked_gate
#print axioms move_iff
#print axioms any_move_iff
end RevisitLockedGate
