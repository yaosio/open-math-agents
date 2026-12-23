import FeedbackCoreBound
namespace ResidualStateClosure
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid FinitePoweredPath BoundedPaidPrimeWalk
set_option maxHeartbeats 8000000

/-- A finite over-approximation of the residual states, ignoring used
bases, suffices to prove absence of steering even for arbitrary powered
acyclic banks. Each allowed transition records its entire numerator. -/
def Closed (W U:Finset ℕ):Prop := ∀ Z∈W,∀ r e Z':ℕ,r.Prime → r≠2 → 0<e → r^e∣Z →
    Z'*r^e=Z*G r (e+1) → Z'∈W∧G r (e+1)∈U

-- Quantify S separately as a finite set.
theorem quiet {F R Z N p:ℕ} {S W U:Finset ℕ} (hp:p.Prime) (hF:F∈W) (hW:Closed W U)
    (hU:∀ u∈U,¬p∣u) (hP:PrimePath F S R Z N): Z∈W∧¬p∣sig R := by
  induction hP with
  | start => exact ⟨hF,by simpa [sig] using hp.not_dvd_one⟩
  | @extend S R Z N k e Z' hP hk hr hRC he hPay hNext ih =>
    have hBase:base k≠2 := by unfold base;omega
    obtain ⟨hZ',hNum⟩:=hW Z ih.1 (base k) e Z' hr hBase he hPay hNext
    refine ⟨hZ',?_⟩
    rw [sigmul (hRC.pow_right _),gpow hr,hp.dvd_mul]
    exact fun h=>h.elim ih.2 (hU _ hNum)

theorem acyclic_quiet {F H p:ℕ} {W U:Finset ℕ} (hF:0<F) (hp:p.Prime) (hFW:F∈W)
    (hW:Closed W U) (hU:∀ u∈U,¬p∣u) (hB:AcyclicPoweredBank.Bank H) (hPay:Den H∣F):¬p∣sig H := by
  obtain ⟨S,Z,N,hP,_,_⟩:=AcyclicPoweredBank.complete hF hB hPay
  exact (quiet hp hFW hW hU hP).2

#print axioms quiet
#print axioms acyclic_quiet
end ResidualStateClosure
