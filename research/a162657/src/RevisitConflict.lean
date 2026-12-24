import RevisitProtectedValve
namespace RevisitConflict
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 6000000

/-- Two enabled divisor-successor rewrites remain individually
enabled in either order iff their combined consumption was paid
initially. A deficit of shared resources cannot be replenished
by the first move's successor, since gcd(D,D+1)=1. -/
theorem commute_iff {Z D E:ℕ} (hD:0<D) (hPayD:D∣Z) (hPayE:E∣Z):
    E∣Z+Z/D ↔ D*E∣Z:=by
  constructor
  · intro h
    obtain ⟨k,hk⟩:=hPayD
    have hDiv:Z/D=k:=by rw [hk,Nat.mul_div_cancel_left _ hD]
    have h1:E∣k*(D+1):=by rw [←show Z+Z/D=k*(D+1) by rw [hDiv,hk];ring];exact h
    have h2:E∣k*D:=by rw [←show Z=k*D by rw [hk];ring];exact hPayE
    have hG:E∣Nat.gcd (k*D) (k*(D+1)):=Nat.dvd_gcd h2 h1
    have hC:D.Coprime (D+1):=by
      show D.gcd (D+1)=1
      apply Nat.dvd_antisymm
      · have hh:=Nat.dvd_sub (Nat.gcd_dvd_right D (D+1)) (Nat.gcd_dvd_left D (D+1))
        simpa using hh
      · exact one_dvd _
    rw [Nat.gcd_mul_left,hC.gcd_eq_one,mul_one] at hG
    obtain ⟨t,ht⟩:=hG
    exact ⟨t,by rw [hk,ht];ring⟩
  · intro h
    obtain ⟨k,hk⟩:=h
    have hDiv:Z/D=E*k:=by rw [hk,show D*E*k=D*(E*k) by ring,Nat.mul_div_cancel_left _ hD]
    refine ⟨k*(D+1),?_⟩
    rw [hDiv,hk]
    ring

/-- Once a target prime is clear, a legal successor rewrite
preserves that fact precisely when the produced divisor avoids it.
Thus clearing a target permanently is a restriction on all later
generated geometric quotients. -/
theorem clear_iff {q Z D:ℕ} (hq:q.Prime) (hD:0<D) (hPay:D∣Z) (hNo:¬q∣Z):
    (¬q∣Z+Z/D) ↔ ¬q∣D+1:=by
  obtain ⟨k,hk⟩:=hPay
  have hDiv:Z/D=k:=by rw [hk,Nat.mul_div_cancel_left _ hD]
  have hkNo:¬q∣k:=fun h=>hNo (by rw [hk];exact dvd_mul_of_dvd_right h _)
  rw [show Z+Z/D=k*(D+1) by rw [hDiv,hk];ring,hq.dvd_mul]
  simp [hkNo]

#print axioms commute_iff
#print axioms clear_iff
end RevisitConflict
