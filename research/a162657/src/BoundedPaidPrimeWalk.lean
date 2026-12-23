import FinitePoweredPath
namespace BoundedPaidPrimeWalk
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid FinitePoweredPath
set_option maxHeartbeats 8000000

/-- Actual prime-power residual walks, with the paid block R, residual Z,
and number of steps N recorded. A step uses a previously unused odd
prime r, with r^e dividing the current residual. -/
inductive PrimePath (F:ℕ):Finset ℕ→ℕ→ℕ→ℕ→Prop
  | start : PrimePath F ∅ 1 F 0
  | extend {S:Finset ℕ} {R Z N k e Z':ℕ} (hP:PrimePath F S R Z N)
      (hk:k∉S) (hr:(base k).Prime) (hRC:R.Coprime (base k)) (he:0<e)
      (hPay:(base k)^e∣Z) (hNext:Z'*(base k)^e=Z*G (base k) (e+1)) :
      PrimePath F (insert k S) (R*(base k)^e) Z' (N+1)

theorem to_abstract {F S R Z N} (hP:PrimePath F S R Z N):FinitePoweredPath.Path F S Z N := by
  induction hP with
  | start => exact FinitePoweredPath.Path.start
  | extend hP hk hr hRC he hPay hNext ih => exact FinitePoweredPath.Path.extend ih hk he hPay hNext

theorem exact_ledger {F S R Z N} (_hF:0<F) (hP:PrimePath F S R Z N):0<R∧F*sig R=Z*R := by
  induction hP with
  | start => simp [sig]
  | @extend S R Z N k e Z' hP hk hr hRC he hPay hNext ih =>
    obtain ⟨hR,hLedger⟩:=ih
    refine ⟨Nat.mul_pos hR (pow_pos hr.pos _),?_⟩
    rw [sigmul (hRC.pow_right _),gpow hr,←mul_assoc,hLedger]
    calc
      Z*R*G (base k) (e+1) = (Z*G (base k) (e+1))*R := by ring
      _ = _ := by rw [←hNext];ring

theorem paid {F S R Z N} (hF:0<F) (hP:PrimePath F S R Z N):Den R∣F := by
  obtain ⟨hR,hEq⟩:=exact_ledger hF hP
  apply (ResidualPoweredCoupon.paid_iff hR hF).2
  rw [hEq]
  exact dvd_mul_left _ _

theorem witness_size {F S R Z N} (hF:0<F) (hP:PrimePath F S R Z N): R≤(F^2)^N := by
  induction hP with
  | start => simp
  | @extend S R Z N k e Z' hP hk hr hRC he hPay hNext ih =>
    rw [pow_succ]
    exact Nat.mul_le_mul ih (next_power_bound hF (to_abstract hP) hPay)

/-- Unconditional finite bound for the entire acyclic prime-power walk
search from any fixed initial stock F. This does not bound internally
cyclic or jointly financed blocks whose individual debt exceeds Z. -/
theorem bounds {F S R Z N} (hF:0<F) (hP:PrimePath F S R Z N):
    0<R∧Den R∣F∧F*sig R=Z*R∧Z≤F^2∧N≤F^2-F∧R≤(F^2)^(F^2-F) := by
  have hA:=FinitePoweredPath.finite hF (to_abstract hP)
  have hR:=exact_ledger hF hP
  refine ⟨hR.1,paid hF hP,hR.2,hA.1,hA.2,(witness_size hF hP).trans ?_⟩
  exact Nat.pow_le_pow_right (by positivity) hA.2

#print axioms exact_ledger
#print axioms paid
#print axioms bounds
end BoundedPaidPrimeWalk
