import IntervalFormula
namespace LB
open Finset
variable {α:Type*} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 200000000
set_option linter.unusedSectionVars false

theorem minimals_add_both_out {P:SPO α} {L:Finset α} {x y:α}
    (h:¬P.le y x) (hx:x∉L) (hy:y∉L):
    minimals (P.add x y) Lᶜ=(minimals P Lᶜ).erase y := by
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨hvL,hmin⟩:=mem_minimals.mp hv
    have hne:v≠y:=by
      intro he
      subst v
      exact hmin x (Finset.mem_compl.mpr hx) (P.add_lt_self h)
    exact Finset.mem_erase.mpr ⟨hne,mem_minimals.mpr ⟨hvL,fun u hu huv=>hmin u hu (P.lt_add_of_lt huv)⟩⟩
  · exact minimals_erase_subset_add h hy

/-- Compute every possible successor potential from the existing down-sets.
Only one available minimum can be lost. This avoids enumerating a new
poset or its down-sets for each possible comparison. -/
theorem intervalPhi_child_formula (P:SPO α) (k:ℕ) (x y:α) (h:¬P.le y x):
    intervalPhi (P.add x y) k =
    ∑ i∈range ((k-1)/2+1),∑ j∈range ((Fintype.card α-k)/2+1),
      Nat.choose (i+j) i * (∑ L∈Down P (k-1-2*i),
        if x∈L then (minimals P Lᶜ).card.choose (2*(i+j)+1)
        else if y∈L then 0
        else ((minimals P Lᶜ).erase y).card.choose (2*(i+j)+1)) := by
  classical
  unfold intervalPhi
  refine Finset.sum_congr rfl fun i hi=>?_
  refine Finset.sum_congr rfl fun j hj=>?_
  congr 1
  rw [Down_add,Finset.sum_filter]
  refine Finset.sum_congr rfl fun L hL=>?_
  have hd: IsDownSet P L:=(mem_Down.mp hL).1
  by_cases hx:x∈L
  · have hd':IsDownSet (P.add x y) L:=(isDownSet_add_iff h hd).mpr (fun _=>hx)
    simp [hx,hd',minimals_add_of_mem h hd hx]
  · by_cases hy:y∈L
    · have hn:¬IsDownSet (P.add x y) L:=fun hp=>hx ((isDownSet_add_iff h hd).mp hp hy)
      simp [hx,hy,hn]
    · have hd':IsDownSet (P.add x y) L:=(isDownSet_add_iff h hd).mpr (fun hp=>False.elim (hy hp))
      simp [hx,hy,hd',minimals_add_both_out h hx hy]

#print axioms intervalPhi_child_formula
end LB
