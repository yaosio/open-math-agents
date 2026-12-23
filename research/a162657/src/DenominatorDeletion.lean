import ThresholdDeletion
import FullFreshPrimeTower
namespace DenominatorDeletion
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open ThresholdDeletion
open scoped BigOperators
set_option maxHeartbeats 12000000

def weight (a:ℕ→ℕ) (r p:ℕ):ℕ:=v p (G r (a r+1))
def slack (Q T:Finset ℕ) (a:ℕ→ℕ) (p:ℕ):ℕ:=if p∈T then 0 else loss (weight a) Q p-a p

theorem valuation {Q:Finset ℕ} (hQ:PrimeSet Q) (a:ℕ→ℕ) (p:ℕ):
    v p (Den (PowProd Q a))=(if p∈Q then a p else 0)-loss (weight a) Q p :=by
  have hPos:=pow_prod_pos hQ a
  rw [den_v hPos (sig_pos hPos),powprod_v hQ,sigma_product hQ]
  unfold loss weight v
  rw [Nat.factorization_prod_apply (fun r _=>(Gpos r _ (Nat.succ_pos _)).ne')]

theorem loss_split {Q U:Finset ℕ} (hU:U⊆Q) (a:ℕ→ℕ) (p:ℕ):
    loss (weight a) (Q\U) p+loss (weight a) U p=loss (weight a) Q p:=by
  unfold loss
  exact Finset.sum_sdiff hU

/-- Unit-power subset deletion preserves the exact denominator iff no
surviving prime loses more valuation credit than its original slack. -/
theorem deletion_iff {Q T U:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q) (hU:U⊆Q)
    (hDis:Disjoint U T) (a t:ℕ→ℕ) (ht:∀p∈T,0<t p)
    (hDen:Den (PowProd Q a)=PowProd T t):
    Den (PowProd (Q\U) a)=PowProd T t ↔ stable Q (weight a) (slack Q T a) U:=by
  have hTP:PrimeSet T:=fun p hp=>hQ p (hT hp)
  have hR:PrimeSet (Q\U):=fun p hp=>hQ p (mem_sdiff.mp hp).1
  have hInit (p:ℕ): (if p∈Q then a p else 0)-loss (weight a) Q p=(if p∈T then t p else 0):=by
    rw [←valuation hQ a p,hDen,powprod_v hTP]
  constructor
  · intro hD p hp hn
    have hOld:=hInit p
    have hSplit:=loss_split hU a p
    have hNew:=valuation hR a p
    rw [hD,powprod_v hTP] at hNew
    have hMem:p∈Q\U:=mem_sdiff.mpr ⟨hp,hn⟩
    by_cases hpT:p∈T
    · simp [slack,hpT,hp,hMem] at hOld hNew ⊢
      have hh:=ht p hpT
      omega
    · simp [slack,hpT,hp,hMem] at hOld hNew ⊢
      omega
  · intro hStable
    apply Nat.eq_of_factorization_eq (den_pos (pow_prod_pos hR a)).ne' (pow_prod_pos hTP t).ne'
    intro p
    change v p (Den (PowProd (Q\U) a))=v p (PowProd T t)
    rw [valuation hR,powprod_v hTP]
    by_cases hpT:p∈T
    · have hp:=hT hpT
      have hn:p∉U:=fun h=>disjoint_left.mp hDis h hpT
      have hMem:p∈Q\U:=mem_sdiff.mpr ⟨hp,hn⟩
      have hOld:=hInit p
      have hSplit:=loss_split hU a p
      have hs:=hStable p hp hn
      simp [slack,hpT,hp,hMem] at hOld hs ⊢
      have hh:=ht p hpT
      omega
    · by_cases hpR:p∈Q\U
      · obtain ⟨hp,hn⟩:=mem_sdiff.mp hpR
        have hOld:=hInit p
        have hSplit:=loss_split hU a p
        have hs:=hStable p hp hn
        simp [slack,hpT,hp,hpR] at hOld hs ⊢
        omega
      · simp [hpT,hpR]

/-- Exact polynomial-round test for any nonempty removable coalition
of auxiliary prime powers, for arbitrary powered witnesses. -/
theorem removable_iff {Q T:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ht:∀p∈T,0<t p) (hDen:Den (PowProd Q a)=PowProd T t):
    (∃U:Finset ℕ,U.Nonempty ∧ U⊆Q ∧ Disjoint U T ∧ Den (PowProd (Q\U) a)=PowProd T t) ↔
    (∃r∈Q,Disjoint (closure Q (weight a) (slack Q T a) {r}) T) :=by
  rw [←singleton_criterion]
  constructor
  · rintro ⟨U,hN,hU,hDis,hD⟩
    exact ⟨U,hN,hU,hDis,(deletion_iff hQ hT hU hDis a t ht hDen).mp hD⟩
  · rintro ⟨U,hN,hU,hDis,hS⟩
    exact ⟨U,hN,hU,hDis,(deletion_iff hQ hT hU hDis a t ht hDen).mpr hS⟩
#print axioms deletion_iff
#print axioms removable_iff
end DenominatorDeletion
