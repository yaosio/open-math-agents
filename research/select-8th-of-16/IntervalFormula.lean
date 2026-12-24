import IntervalHistogram
namespace LB
open Finset
variable {α:Type*} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 200000000
set_option linter.unusedSectionVars false

theorem intervalSet_disjoint (s:α→Fin 3) {a b:Fin 3} (h:a≠b):
    Disjoint (intervalSet s a) (intervalSet s b) := by
  apply Finset.disjoint_left.mpr
  intro u ha hb
  exact h ((mem_intervalSet.mp ha).symm.trans (mem_intervalSet.mp hb))

theorem intervalSet_card_partition (s:α→Fin 3):
    (intervalSet s 0).card+(intervalSet s 1).card+(intervalSet s 2).card=Fintype.card α := by
  have he:(intervalSet s 0∪intervalSet s 1)∪intervalSet s 2=univ:=by
    ext u
    simp only [Finset.mem_union,Finset.mem_univ,mem_intervalSet,iff_true]
    omega
  have h1:=intervalSet_disjoint s (a:=0) (b:=1) (by decide)
  have h2:Disjoint (intervalSet s 0∪intervalSet s 1) (intervalSet s 2):=by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    rw [Finset.mem_union] at hu
    rcases hu with hu|hu
    · exact Finset.disjoint_left.mp (intervalSet_disjoint s (a:=0) (b:=2) (by decide)) hu hv
    · exact Finset.disjoint_left.mp (intervalSet_disjoint s (a:=1) (b:=2) (by decide)) hu hv
  have hh:=congrArg Finset.card he
  rw [Finset.card_union_of_disjoint h2,Finset.card_union_of_disjoint h1,Finset.card_univ] at hh
  exact hh

theorem mem_intervalLabels_indices {P:SPO α} {k i j:ℕ} {s:α→Fin 3}
    (hi:2*i≤k-1) (hj:2*j≤Fintype.card α-k)
    (hk1:1≤k) (hk2:k≤Fintype.card α):
    s∈intervalLabels P (k-1-2*i) (2*(i+j)+1) ↔
      IntervalLabelOK P k s ∧ intervalLowIndex k s=i ∧ intervalHighIndex k s=j := by
  rw [mem_intervalLabels]
  have hp:=intervalSet_card_partition s
  constructor
  · rintro ⟨hg,hL,hM⟩
    have hU:(intervalSet s 2).card+2*j=Fintype.card α-k:=by omega
    have hI:intervalLowIndex k s=i:=by unfold intervalLowIndex;omega
    have hJ:intervalHighIndex k s=j:=by unfold intervalHighIndex;omega
    exact ⟨⟨hg,by omega,by omega,by omega,by omega⟩,hI,hJ⟩
  · rintro ⟨⟨hg,hL,hU,hM,hN⟩,hI,hJ⟩
    exact ⟨hg,by omega,by omega⟩

theorem intervalWeight_sum_indices (P:SPO α) {k:ℕ} (hk1:1≤k) (hk2:k≤Fintype.card α) (s:α→Fin 3):
    intervalWeight P k s =
    ∑ i∈range ((k-1)/2+1),∑ j∈range ((Fintype.card α-k)/2+1),
      if s∈intervalLabels P (k-1-2*i) (2*(i+j)+1) then Nat.choose (i+j) i else 0 := by
  classical
  unfold intervalWeight
  by_cases h:IntervalLabelOK P k s
  · rw [if_pos h,Finset.sum_eq_single (intervalLowIndex k s)]
    · rw [Finset.sum_eq_single (intervalHighIndex k s)]
      · rw [if_pos]
        have hi:2*intervalLowIndex k s≤k-1:=by have:=h.2.1;omega
        have hj:2*intervalHighIndex k s≤Fintype.card α-k:=by have:=h.2.2.1;omega
        exact mem_intervalLabels_indices hi hj hk1 hk2 |>.mpr ⟨h,rfl,rfl⟩
      · intro j hj hne
        rw [if_neg]
        intro hh
        have hi:2*intervalLowIndex k s≤k-1:=by have:=h.2.1;omega
        have hj':2*j≤Fintype.card α-k:=by have:=Finset.mem_range.mp hj;omega
        exact hne ((mem_intervalLabels_indices hi hj' hk1 hk2).mp hh).2.2.symm
      · intro hj
        exfalso
        apply hj
        rw [Finset.mem_range]
        have:=h.2.2.1
        omega
    · intro i hi hne
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      intro hh
      have hi':2*i≤k-1:=by have:=Finset.mem_range.mp hi;omega
      have hj':2*j≤Fintype.card α-k:=by have:=Finset.mem_range.mp hj;omega
      exact hne ((mem_intervalLabels_indices hi' hj' hk1 hk2).mp hh).2.1.symm
    · intro hi
      exfalso
      apply hi
      rw [Finset.mem_range]
      have:=h.2.1
      omega
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    intro hh
    have hi':2*i≤k-1:=by have:=Finset.mem_range.mp hi;omega
    have hj':2*j≤Fintype.card α-k:=by have:=Finset.mem_range.mp hj;omega
    exact h ((mem_intervalLabels_indices hi' hj' hk1 hk2).mp hh).1

noncomputable def intervalPhi (P:SPO α) (k:ℕ):ℕ :=
  ∑ i∈range ((k-1)/2+1),∑ j∈range ((Fintype.card α-k)/2+1),
    Nat.choose (i+j) i * (∑ L ∈ Down P (k-1-2*i),
      (minimals P Lᶜ).card.choose (2*(i+j)+1))

theorem intervalTokens_card_eq_phi (P:SPO α) {k:ℕ}
    (hk1:1≤k) (hk2:k≤Fintype.card α):
    (intervalTokens P k).card=intervalPhi P k := by
  classical
  rw [intervalTokens_card_eq_sum,intervalPhi]
  simp_rw [intervalWeight_sum_indices P hk1 hk2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi=>?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj=>?_
  rw [←intervalLabels_card_histogram]
  rw [←Finset.sum_filter]
  simp [mul_comm]

theorem intervalPhi_le_two_pow_of_cost (P:SPO α) {k:ℕ} (hk1:1≤k) (hk2:k≤Fintype.card α)
    (T:CTree α) (hT:Correct P k T) (d:ℕ)
    (hd:∀ f, IsLinExt P f→T.pathLen f≤d):
    intervalPhi P k≤2^d := by
  rw [←intervalTokens_card_eq_phi P hk1 hk2]
  exact intervalTokens_le_two_pow_of_cost P hk1 hk2 T hT d hd

#print axioms intervalTokens_card_eq_phi
#print axioms intervalPhi_le_two_pow_of_cost
end LB
