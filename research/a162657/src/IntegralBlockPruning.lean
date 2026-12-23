import OddPoweredIntegralBound
import DenominatorDeletion
namespace IntegralBlockPruning
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset ThresholdDeletion DenominatorDeletion
open scoped BigOperators
set_option maxHeartbeats 10000000

theorem sigma_val {Q:Finset ℕ} (hQ:PrimeSet Q) (a:ℕ→ℕ) (p:ℕ):
    v p (sig (PowProd Q a))=loss (weight a) Q p:=by
  rw [sigma_product hQ]
  unfold loss weight v
  exact Nat.factorization_prod_apply (fun r _=>(Gpos r _ (Nat.succ_pos _)).ne')

/-- A fully paid auxiliary coalition which receives no outside credit
has integral abundancy, even if internally it contains a powered cycle. -/
theorem autonomous_integral {Q T U:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (hU:U⊆Q) (hDis:Disjoint U T) (a t:ℕ→ℕ) (hD:Den (PowProd Q a)=PowProd T t)
    (hNo:∀p∈U,loss (weight a) (Q\U) p=0):
    ∃K:ℕ,0<K ∧ sig (PowProd U a)=K*PowProd U a:=by
  have hUP:PrimeSet U:=fun p hp=>hQ p (hU hp)
  have hTP:PrimeSet T:=fun p hp=>hQ p (hT hp)
  have hA:=pow_prod_pos hUP a
  have hSig:=sig_pos hA
  have hPay:PowProd U a∣sig (PowProd U a):=by
    apply (Nat.factorization_le_iff_dvd hA.ne' hSig.ne').mp
    intro p
    change v p (PowProd U a)≤v p (sig (PowProd U a))
    rw [powprod_v hUP,sigma_val hUP]
    by_cases hp:p∈U
    · have hq:=hU hp
      have ht:p∉T:=fun h=>disjoint_left.mp hDis hp h
      have hVal:=valuation hQ a p
      rw [hD,powprod_v hTP] at hVal
      have hSplit:=loss_split hU a p
      have hN:=hNo p hp
      simp [hq,ht,hp] at hVal ⊢
      omega
    · simp [hp]
  obtain ⟨K,hK⟩:=hPay
  have hK0:0<K:=by by_contra! h;rw [show K=0 by omega,mul_zero] at hK;omega
  exact ⟨K,hK0,hK.trans (mul_comm _ _)⟩

/-- An off-target integral block of index <=4 can be stripped together
with any remaining squarefree 2 and 3, whenever all targets exceed 3.
This eliminates arbitrary autonomous one-powered-odd blocks via the
integral cap theorem, rather than assuming they cannot exist. -/
theorem low_index_removable {Q T U:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (hU:U⊆Q) (hN:U.Nonempty) (hDis:Disjoint U T) (a t:ℕ→ℕ)
    (ht:∀p∈T,0<t p) (hLarge:∀p∈T,3<p) (hD:Den (PowProd Q a)=PowProd T t)
    {K:ℕ} (hK:0<K) (hK4:K≤4) (hInt:sig (PowProd U a)=K*PowProd U a)
    (hSmall:∀ r∈Q, r ∉ U → r ≤ 3 → a r = 1):
    ∃ V:Finset ℕ,V.Nonempty ∧ V⊆Q ∧ Disjoint V T ∧ Den (PowProd (Q\V) a)=PowProd T t:=by
  classical
  let S:Finset ℕ:=(Q.filter (fun r=>r≤3))\U
  let V:=U∪S
  have hS:S⊆Q:=fun r hr=>(mem_filter.mp (mem_sdiff.mp hr).1).1
  have hV:V⊆Q:=union_subset hU hS
  have hSD:Disjoint U S:=disjoint_left.mpr (fun r hr hS=>(mem_sdiff.mp hS).2 hr)
  have hST:Disjoint S T:=disjoint_left.mpr (by intro r hr htR;have hh: r≤3:=(mem_filter.mp (mem_sdiff.mp hr).1).2;have hL:=hLarge r htR;omega)
  have hVT:Disjoint V T:=disjoint_union_left.mpr ⟨hDis,hST⟩
  refine ⟨V,hN.mono subset_union_left,hV,hVT,(deletion_iff hQ hT hV hVT a t ht hD).mpr ?_⟩
  intro p hp hn
  have hpU:p∉U:=fun h=>hn (mem_union_left _ h)
  have hp3:3<p:=by by_contra! h;exact hn (mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,h⟩,hpU⟩))
  have hp5:4<p:=by
    have hPrime:=hQ p hp
    by_contra! h
    have h4:p=4:=by omega
    exact (by decide : ¬Nat.Prime 4) (h4 ▸ hPrime)
  have hUP:PrimeSet U:=fun r hr=>hQ r (hU hr)
  have hLU:loss (weight a) U p=0:=by
    rw [←sigma_val hUP a p,hInt,v_mul hK (pow_prod_pos hUP _),powprod_v hUP,if_neg hpU,add_zero]
    exact Nat.factorization_eq_zero_of_not_dvd (fun hd=>by have h:=Nat.le_of_dvd hK hd;omega)
  have hLS:loss (weight a) S p=0:=by
    unfold loss
    apply sum_eq_zero
    intro r hr
    have hR:r∈Q:=hS hr
    have hR3:r≤3:=(mem_filter.mp (mem_sdiff.mp hr).1).2
    have hRnot:r∉U:=(mem_sdiff.mp hr).2
    rw [weight,hSmall r hR hRnot hR3]
    have hCases:r=2∨r=3:=by have h:=(hQ r hR).two_le;omega
    rcases hCases with rfl|rfl
    · rw [show G 2 (1+1)=3 by decide]
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd=>by have h:=Nat.le_of_dvd (by decide :0<3) hd;omega)
    · rw [show G 3 (1+1)=4 by decide]
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd=>by have h:=Nat.le_of_dvd (by decide :0<4) hd;omega)
  have hZero:loss (weight a) V p=0:=by
    change (∑r∈U∪S,weight a r p)=0
    rw [sum_union hSD]
    exact congrArg₂ (·+·) hLU hLS
  rw [hZero];exact Nat.zero_le _
#print axioms autonomous_integral
#print axioms low_index_removable
end IntegralBlockPruning
