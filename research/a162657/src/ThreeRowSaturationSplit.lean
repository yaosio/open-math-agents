import ThreeRowApprox
namespace ThreeRowSaturationSplit
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open CyclicBlockWalk RankTwoSaturation ThreeRowReveal
open scoped BigOperators
set_option maxHeartbeats 11000000

def known (S:Finset ℕ) (e:ℕ→ℕ) (C:ℕ):Finset ℕ:=S.filter (fun p=>p^(e p+1)≤C)
def bases (S:Finset ℕ) (C:ℕ):Finset ℕ:=S.filter (fun p=>p≤C)

theorem product_approx {S:Finset ℕ} {e:ℕ→ℕ} {C:ℕ} (hS:∀p∈S,p.Prime):
    (∏p∈S,ap p (e p) C)=(∏p∈known S e C,row p (e p))*(∏p∈bases S C\known S e C,sat p):=by
  classical
  let F:=known S e C
  let P:=bases S C
  have hFS:F⊆S:=filter_subset _ _
  have hPS:P⊆S:=filter_subset _ _
  rw [←Finset.prod_sdiff (f:=fun p=>ap p (e p) C) hFS,mul_comm]
  have hF:(∏p∈F,ap p (e p) C)=∏p∈F,row p (e p):=by
    apply Finset.prod_congr rfl
    intro p hp
    exact ap_full (mem_filter.mp hp).2
  have hSub:P\F⊆S\F:=fun p hp=>mem_sdiff.mpr ⟨hPS (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩
  have hR:(∏p∈S\F,ap p (e p) C)=∏p∈P\F,sat p:=by
    rw [←Finset.prod_subset hSub (f:=fun p=>ap p (e p) C) (by
      intro p hp hNo
      obtain ⟨hpS,hpF⟩:=mem_sdiff.mp hp
      have hf:¬p^(e p+1)≤C:=fun h=>hpF (mem_filter.mpr ⟨hpS,h⟩)
      have hb:¬p≤C:=fun h=>hNo (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpS,h⟩,hpF⟩)
      exact ap_none hf hb)]
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hpP,hpF⟩:=mem_sdiff.mp hp
    exact ap_base (hS p (hPS hpP)).two_le (fun h=>hpF (mem_filter.mpr ⟨hPS hpP,h⟩)) (mem_filter.mp hpP).2
  rw [hF,hR]

theorem residual_equality {S:Finset ℕ} {e:ℕ→ℕ} {C:ℕ} (hS:∀p∈S,p.Prime)
    (he:∀p∈S,0<e p) (hEq:(∏p∈S,row p (e p))=∏p∈S,ap p (e p) C):
    (∏p∈S\known S e C,row p (e p))=∏p∈bases S C\known S e C,sat p:=by
  have hFS:known S e C⊆S:=filter_subset _ _
  rw [←Finset.prod_sdiff (f:=fun p=>row p (e p)) hFS,product_approx hS,mul_comm (∏p∈known S e C,row p (e p))] at hEq
  have hF:0<∏p∈known S e C,row p (e p):=Finset.prod_pos (fun p hp=>by have hh:=row_gt_one (hS p (hFS hp)).two_le (he p (hFS hp));linarith)
  exact mul_right_cancel₀ hF.ne' hEq

theorem row_product_frac (S:Finset ℕ) (e:ℕ→ℕ):
    (∏p∈S,row p (e p))=((∏p∈S,G p (e p+1)):ℕ)/(∏p∈S,p^(e p):ℕ):=by
  unfold row
  rw [Finset.prod_div_distrib]
  push_cast
  rfl

theorem sat_product_frac {S:Finset ℕ} (hS:∀p∈S,p.Prime):
    (∏p∈S,sat p)=((∏p∈S,p):ℕ)/(∏p∈S,(p-1):ℕ):=by
  have hh:∀p∈S,sat p=(p:ℚ)/((p-1:ℕ):ℚ):=by
    intro p hp
    unfold sat
    rw [Nat.cast_sub (by have h:2≤p:=(hS p hp).two_le;omega)]
    norm_num
  rw [Finset.prod_congr rfl hh,Finset.prod_div_distrib]
  simp only [Nat.cast_prod]

theorem odd_product (S:Finset ℕ) (f:ℕ→ℕ) (h:∀p∈S,Odd (f p)):Odd (∏p∈S,f p):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert p S hp ih=>rw [prod_insert hp];exact (h _ (mem_insert_self _ _)).mul (ih (fun q hq=>h q (mem_insert_of_mem hq)))

theorem odd_residual_no_eq {R U:Finset ℕ} {e:ℕ→ℕ}
    (hR:∀p∈R,p.Prime) (hU:U⊆R) (hRn:R.Nonempty)
    (hOdd:∀p∈R,p≠2) (he:∀p∈R,0<e p):
    (∏p∈R,row p (e p))≠∏p∈U,sat p:=by
  classical
  intro hEq
  by_cases hUn:U.Nonempty
  · let A:=∏p∈U,p
    let B:=∏p∈U,(p-1)
    let N:=∏p∈R,G p (e p+1)
    let D:=∏p∈R,p^(e p)
    have hA:Odd A:=odd_product U id (fun p hp=>(hR p (hU hp)).odd_of_ne_two (hOdd p (hU hp)))
    have hD:Odd D:=odd_product R (fun p=>p^(e p)) (fun p hp=>((hR p hp).odd_of_ne_two (hOdd p hp)).pow)
    obtain ⟨q,hq⟩:=hUn
    have hQ:Odd q:=(hR q (hU hq)).odd_of_ne_two (hOdd q (hU hq))
    have hQ2:2≤q:=(hR q (hU hq)).two_le
    have hEven:Even (q-1):=by rw [Nat.even_iff,Nat.odd_iff] at *;omega
    have hB:Even B:=by
      rw [even_iff_two_dvd] at hEven ⊢
      exact hEven.trans (dvd_prod_of_mem (fun p=>p-1) hq)
    have hBp:0<B:=Finset.prod_pos (fun p hp=>by change 0<p-1;have hh:2≤p:=(hR p (hU hp)).two_le;omega)
    have hDp:0<D:=Finset.prod_pos (fun p hp=>pow_pos (hR p hp).pos _)
    rw [row_product_frac,sat_product_frac (fun p hp=>hR p (hU hp))] at hEq
    change (N:ℚ)/D=(A:ℚ)/B at hEq
    have hCross:N*B=A*D:=by
      have hh:(N:ℚ)*B=(A:ℚ)*D:=(div_eq_div_iff (by exact_mod_cast hDp.ne') (by exact_mod_cast hBp.ne')).mp hEq
      exact_mod_cast hh
    have hAE:Even (A*D):=hCross ▸ hB.mul_left N
    have hAO:=hA.mul hD
    rw [Nat.even_iff] at hAE
    rw [Nat.odd_iff] at hAO
    omega
  · have hEmpty:U=∅:=not_nonempty_iff_eq_empty.mp hUn
    rw [hEmpty,prod_empty] at hEq
    have hGt:(∏_p∈R,(1:ℚ))<∏p∈R,row p (e p):=Finset.prod_lt_prod_of_nonempty (fun _ _=>by norm_num) (fun p hp=>row_gt_one (hR p hp).two_le (he p hp)) hRn
    simp [hEq] at hGt

/-- An exact saturation, with at least one unrevealed row,
necessarily leaves the binary row unresolved. -/
theorem binary_unresolved {S:Finset ℕ} {e:ℕ→ℕ} {C:ℕ}
    (hS:∀p∈S,p.Prime) (he:∀p∈S,0<e p) (hF:known S e C≠S)
    (hEq:(∏p∈S,row p (e p))=∏p∈S,ap p (e p) C):
    2∈S\known S e C:=by
  classical
  by_contra hNo
  have hR:(S\known S e C).Nonempty:=by
    by_contra hn
    have hE:S\known S e C=∅:=not_nonempty_iff_eq_empty.mp hn
    exact hF (Subset.antisymm (filter_subset _ _) (by
      intro p hp
      by_contra hNot
      have hh:p∈S\known S e C:=mem_sdiff.mpr ⟨hp,hNot⟩
      simp [hE] at hh))
  have hh:=residual_equality hS he hEq
  have hSub:bases S C\known S e C⊆S\known S e C:=by
    intro p hp
    exact mem_sdiff.mpr ⟨(filter_subset _ _) (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩
  exact odd_residual_no_eq (fun p hp=>hS p (mem_sdiff.mp hp).1) hSub hR
    (fun p hp heq=>hNo (heq ▸ hp)) (fun p hp=>he p (mem_sdiff.mp hp).1) hh

#print axioms binary_unresolved
end ThreeRowSaturationSplit
