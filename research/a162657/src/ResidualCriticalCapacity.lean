import CriticalSquarefreePaths
namespace ResidualCriticalCapacity
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open ThresholdDeletion DenominatorDeletion CriticalSquarefreePaths
open scoped BigOperators
set_option maxHeartbeats 10000000

/-- The critical supply capacity for an arbitrary chosen subset S of
rows is bounded by the remaining debt after all rows outside S pay.
If the outside core already pays an auxiliary, no row in S is essential
for that auxiliary. For a target, bound by exact credit coming from S. -/
theorem residual_capacity {Q T S:Finset ℕ} (hS:S⊆Q) (a:ℕ→ℕ) (p:ℕ)
    (hPaid:p∉T→a p≤loss (weight a) Q p):
    (S.filter (fun r=>slack Q T a p<weight a r p)).card≤
      if p∈T then loss (weight a) S p else a p-loss (weight a) (Q\S) p:=by
  let C:=S.filter (fun r=>slack Q T a p<weight a r p)
  let H:=loss (weight a) S p
  let Z:=loss (weight a) (Q\S) p
  let W:=slack Q T a p
  have hSum:C.card*(W+1)≤H:=by
    calc
      _=∑ r∈C,(W+1):=by simp
      _≤∑ r∈C,weight a r p:=sum_le_sum (fun r hr=>Nat.succ_le_of_lt (mem_filter.mp hr).2)
      _≤H:=loss_mono (w:=weight a) (filter_subset _ _) p
  by_cases h:p∈T
  · simpa [C,H,W,slack,h] using hSum
  · rw [if_neg h]
    change C.card≤a p-Z
    have hSplit:Z+H=loss (weight a) Q p:=loss_split hS a p
    have hPaid':a p≤loss (weight a) Q p:=hPaid h
    have hWE:W=Z+H-a p:=by simp [W,slack,h,hSplit]
    have hBound:H≤(a p-Z)+W:=by omega
    by_contra! hn
    have hc:(a p-Z+1)*(W+1)≤C.card*(W+1):=Nat.mul_le_mul_right _ hn
    have hExpand:(a p-Z+1)*(W+1)=(a p-Z+1)*W+(a p-Z+1):=by rw [Nat.mul_add,Nat.mul_one]
    have hW:W≤(a p-Z+1)*W:=Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega

/-- The target-side residual demand is exactly the incoming credit of
removed rows, provided the original denominator is known. -/
theorem target_residual {Q T S:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q) (hS:S⊆Q)
    (a t:ℕ→ℕ) (hD:Den (PowProd Q a)=PowProd T t)
    {p:ℕ} (hp:p∈T) (hPos:0<t p):
    loss (weight a) S p=a p-t p-loss (weight a) (Q\S) p:=by
  have hTP:PrimeSet T:=fun q hq=>hQ q (hT hq)
  have hVal:=valuation hQ a p
  rw [hD,powprod_v hTP] at hVal
  simp [hp,hT hp] at hVal
  have hSplit:=loss_split hS a p
  omega
#print axioms residual_capacity
#print axioms target_residual
end ResidualCriticalCapacity
