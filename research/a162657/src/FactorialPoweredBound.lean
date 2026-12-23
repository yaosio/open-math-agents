import AcyclicPoweredBank
namespace FactorialPoweredBound
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid FinitePoweredPath BoundedPaidPrimeWalk
set_option maxHeartbeats 8000000

/-- Every paid acyclic powered bank divides (F²)!: unlike an arbitrary
finite search cutoff, each individually funded power is absolutely
bounded by F² and all distinct powers are coprime. -/
theorem path_dvd_factorial {F S R Z N} (hF:0<F) (hP:PrimePath F S R Z N): R∣(F^2).factorial := by
  induction hP with
  | start => exact one_dvd _
  | @extend S R Z N k e Z' hP hk hr hRC he hPay hNext ih =>
    have hBound:=next_power_bound hF (to_abstract hP) hPay
    have hD:(base k)^e∣(F^2).factorial:=Nat.dvd_factorial (pow_pos hr.pos _) hBound
    exact (hRC.pow_right _).mul_dvd_of_dvd_of_dvd ih hD

theorem bank_dvd_factorial {F H:ℕ} (hF:0<F) (hB:AcyclicPoweredBank.Bank H) (hPay:Den H∣F):H∣(F^2).factorial := by
  obtain ⟨S,Z,N,hP,_,_⟩:=AcyclicPoweredBank.complete hF hB hPay
  exact path_dvd_factorial hF hP

/-- Any paid bank violating this structural bound cannot have an acyclic
source-removal ordering. Its helper-to-helper credit must be cyclic. -/
theorem beyond_requires_cycle {F H:ℕ} (hF:0<F) (hPay:Den H∣F) (hBad:¬H∣(F^2).factorial):¬AcyclicPoweredBank.Bank H :=
  fun hB=>hBad (bank_dvd_factorial hF hB hPay)

#print axioms path_dvd_factorial
#print axioms bank_dvd_factorial
#print axioms beyond_requires_cycle
end FactorialPoweredBound
