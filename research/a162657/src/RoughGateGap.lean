import RoughPaidBlock
namespace RoughGateGap
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 7000000

/-- Only one prime divisor of each return gate is needed. Any upper bound
on Jacobsthal gaps for at most |S| primes supplies a quiet window,
independent of the sizes of the receiver primes. -/
theorem window_from_gate_gap {S:Finset ℕ} (hS:PrimeSet S) {K:ℕ}
    (hGap:∀F:Finset ℕ,PrimeSet F→F.card≤S.card→∀x:ℕ,
      ∃j:ℕ,0<j ∧ j≤K ∧ ∀r∈F,¬r∣(x+j+1)):
    ∀p∈S,∀x:ℕ,∃j:ℕ,0<j ∧ j≤K ∧ QuietAt S p (x+j+1) := by
  classical
  intro p hp x
  let Q:=S.erase p
  let ell:=fun q=>(OneCarrierWindow.gates S hS p q).minFac
  let F:=Q.image ell
  have hF:PrimeSet F:=by
    intro r hr
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hr
    have hg:2≤OneCarrierWindow.gates S hS p q:=
      (OneCarrierWindow.gate_spec hS hp (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm).1
    exact Nat.minFac_prime (by omega)
  have hCard:F.card≤S.card:=card_image_le.trans (card_le_card (erase_subset _ _))
  obtain ⟨j,hj,hK,hA⟩:=hGap F hF hCard x
  refine ⟨j,hj,hK,?_⟩
  apply quiet_of_no_other hS (by omega)
  intro q hq hqs hD
  have hqQ:q∈Q:=mem_erase.mpr ⟨hqs,hq⟩
  have hd:OneCarrierWindow.gates S hS p q∣x+j+1:=
    ((OneCarrierWindow.gate_spec hS hp hq hqs.symm).2 _).mp hD
  exact hA (ell q) (mem_image.mpr ⟨q,hqQ,rfl⟩) ((Nat.minFac_dvd _).trans hd)

#print axioms window_from_gate_gap
end RoughGateGap
