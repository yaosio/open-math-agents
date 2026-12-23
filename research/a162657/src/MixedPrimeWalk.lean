import MixedPoweredPathBound
namespace MixedPrimeWalk
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid FinitePoweredPath MixedPoweredPathBound
set_option maxHeartbeats 9000000

/-- Actual paid prime powers, recording all used odd bases and whether
the binary row was inserted. -/
inductive Walk (F:ℕ):Finset ℕ→Bool→ℕ→ℕ→ℕ→Prop
  | start : Walk F ∅ false 1 F 0
  | odd {S:Finset ℕ} {B:Bool} {R Z N k e Z':ℕ} (hP:Walk F S B R Z N)
      (hk:k∉S) (hr:(base k).Prime) (hRC:R.Coprime (base k)) (he:0<e)
      (hPay:(base k)^e∣Z) (hNext:Z'*(base k)^e=Z*G (base k) (e+1)) :
      Walk F (insert k S) B (R*(base k)^e) Z' (N+1)
  | even {S:Finset ℕ} {R Z N e Z':ℕ} (hP:Walk F S false R Z N)
      (hRC:R.Coprime 2) (he:0<e) (hPay:2^e∣Z) (hNext:Z'*2^e=Z*G 2 (e+1)):
      Walk F S true (R*2^e) Z' (N+1)

theorem abstract_path {F S B R Z N} (hP:Walk F S B R Z N):MixedPath F S B Z N := by
  induction hP with
  | start => exact MixedPath.start
  | odd _ hk _ _ he hPay hNext ih => exact MixedPath.odd ih hk he hPay hNext
  | even _ _ he hPay hNext ih => exact MixedPath.even ih he hPay hNext

theorem used_dvd {F S B R Z N} (hP:Walk F S B R Z N):
    (∀ k∈S,base k∣R)∧(B=true→2∣R) := by
  induction hP with
  | start => simp
  | @odd S B R Z N k e Z' hP hk hr hRC he hPay hNext ih =>
    refine ⟨?_,fun hb=>dvd_mul_of_dvd_left (ih.2 hb) _⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hm
    · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    · exact dvd_mul_of_dvd_left (ih.1 j hm) _
  | @even S R Z N e Z' hP hRC he hPay hNext ih =>
    exact ⟨fun k hk=>dvd_mul_of_dvd_left (ih.1 k hk) _,fun _=>dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _⟩

theorem factorial_bound {F S B R Z N} (hF:0<F) (hP:Walk F S B R Z N):R∣(4*F^2).factorial := by
  induction hP with
  | start => exact one_dvd _
  | @odd S B R Z N k e Z' hP hk hr hRC he hPay hNext ih =>
    have hAbs:=abstract_path hP
    have hBound:=Nat.le_of_dvd (MixedPoweredPathBound.invariants hF hAbs).1 hPay
    have hD:(base k)^e∣(4*F^2).factorial:=Nat.dvd_factorial (pow_pos hr.pos _) (hBound.trans (MixedPoweredPathBound.finite hF hAbs).1)
    exact (hRC.pow_right _).mul_dvd_of_dvd_of_dvd ih hD
  | @even S R Z N e Z' hP hRC he hPay hNext ih =>
    have hAbs:=abstract_path hP
    have hBound:=Nat.le_of_dvd (MixedPoweredPathBound.invariants hF hAbs).1 hPay
    have hD:2^e∣(4*F^2).factorial:=Nat.dvd_factorial (by positivity) (hBound.trans (MixedPoweredPathBound.finite hF hAbs).1)
    exact (hRC.pow_right _).mul_dvd_of_dvd_of_dvd ih hD

#print axioms factorial_bound
end MixedPrimeWalk
