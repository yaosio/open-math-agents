import RevisitDecision
namespace RevisitLastStep
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid

/-- A final canonical move succeeds exactly when its consumed
divisor absorbs all target-residual stock and its successor is
coprime to the target. This is an exact synthesis condition,
not a statement that such a state is universally reachable. -/
theorem accept_iff {n Z D:ℕ} (hD:D∣Z):
    n.Coprime (Z+Z/D)↔n.Coprime (Z/D)∧n.Coprime (D+1):=by
  have hEq:Z+Z/D=(Z/D)*(D+1):=by
    rw [mul_add,mul_one,Nat.div_mul_cancel hD]
  rw [hEq,Nat.coprime_mul_iff_right]

theorem complete_if {n m Z k p d:ℕ} (hn:0<n)
    (h:RevisitCanonicalWalk.Walk true n m Z k)
    (hLegal:RevisitDecision.Legal m Z p d)
    (hOld:n.Coprime (Z/RevisitDecision.D p (v p m) d))
    (hNew:n.Coprime (RevisitDecision.D p (v p m) d+1)):
    Den (m*p^d)=n:=by
  have hStep:=RevisitDecision.legal_step hn h hLegal
  have hPay:=hLegal.2.2.2
  have hC:n.Coprime (RevisitDecision.next m Z p d):=
    (accept_iff hPay).mpr ⟨hOld,hNew⟩
  exact RevisitPaidWalk.sound hn (RevisitCanonicalWalk.to_paid hn hStep) hC

#print axioms accept_iff
#print axioms complete_if
end RevisitLastStep
