import RankThreeFiniteSCC
import BankDecision
namespace RankThreeDecision
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 6000000

/-- An executable finite decision procedure for the ordered
rank-three SCC witness class. The bound is deliberately enormous;
this definition is a decidability result, not a fast solver. -/
def solve (n:ℕ):Bool :=
  (List.range (RankThreeFiniteSCC.witnessCap n+1)).any (fun m=>
    decide (0<m∧Den m=n) && BankDecision.bankDecide 3 m)

theorem solve_iff {n:ℕ} (hn:0<n):
    solve n=true ↔ ∃m:ℕ,0<m∧SCCRankBound.Bank 3 m∧Den m=n := by
  unfold solve
  rw [List.any_eq_true]
  constructor
  · rintro ⟨m,_,h⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨m,h.1.1,(BankDecision.bankDecide_iff 3 m).mp h.2,h.1.2⟩
  · intro h
    obtain ⟨m,hm,hBound,hBank,hDen⟩:=(RankThreeFiniteSCC.finite_iff n hn).mp h
    refine ⟨m,List.mem_range.mpr (by omega),?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨hm,hDen⟩,(BankDecision.bankDecide_iff 3 m).mpr hBank⟩

#print axioms solve_iff
end RankThreeDecision
