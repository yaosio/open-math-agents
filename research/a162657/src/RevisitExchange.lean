import RevisitMinimalWalk
namespace RevisitExchange
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000

/-- Independent moves commute whenever their combined consumed
divisors are funded, even if those divisors are not coprime. -/
theorem independent_rewrites {Z D E:ℕ} (hD:0<D) (hE:0<E) (hPay:D*E∣Z):
    E∣(Z+Z/D) ∧ D∣(Z+Z/E) ∧
    (Z+Z/D)+(Z+Z/D)/E=(Z+Z/E)+(Z+Z/E)/D:=by
  obtain ⟨k,hk⟩:=hPay
  have hZD:Z/D=E*k:=by rw [hk,show D*E*k=D*(E*k) by ring,Nat.mul_div_cancel_left _ hD]
  have hZE:Z/E=D*k:=by rw [hk,show D*E*k=E*(D*k) by ring,Nat.mul_div_cancel_left _ hE]
  have h1:Z+Z/D=E*(k*(D+1)):=by rw [hZD,hk];ring
  have h2:Z+Z/E=D*(k*(E+1)):=by rw [hZE,hk];ring
  refine ⟨⟨_,h1⟩,⟨_,h2⟩,?_⟩
  rw [h1,h2,Nat.mul_div_cancel_left _ hE,Nat.mul_div_cancel_left _ hD]
  ring

/-- Scaling available stock can only relax the lock-period gate;
the new least period divides the old one. -/
theorem locked_period_antitone {p L Z W g h:ℕ} (hZ:Z∣W)
    (hG:∀k:ℕ,G p L∣Z*G p k↔g∣k)
    (hH:∀k:ℕ,G p L∣W*G p k↔h∣k):h∣g:=by
  apply (hH g).mp
  obtain ⟨t,ht⟩:=hZ
  rw [ht,show Z*t*G p g=(Z*G p g)*t by ring]
  exact dvd_mul_of_dvd_left ((hG g).mpr (dvd_refl _)) _

/-- The least locked period is unique; equivalent descriptions
of a state cannot change its minimal legal move. -/
theorem locked_period_unique {p L Z g h:ℕ}
    (hG:∀k:ℕ,G p L∣Z*G p k↔g∣k)
    (hH:∀k:ℕ,G p L∣Z*G p k↔h∣k):g=h:=by
  exact Nat.dvd_antisymm ((hG h).mp ((hH h).mpr (dvd_refl _)))
    ((hH g).mp ((hG g).mpr (dvd_refl _)))

#print axioms independent_rewrites
#print axioms locked_period_antitone
end RevisitExchange
