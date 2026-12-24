import MarkedKraft
namespace LB
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of remaining possible answers other than the marked key in an
initial set containing that key. All such answers put it below the answer. -/
noncomputable def markedCandidates (P : SPO α) (A : Finset α) (m : α) : ℕ :=
  ((maximals P A).erase m).card

def positiveWeight (r : ℕ) : ℕ := if r=0 then 0 else 2^(r-1)

theorem positiveWeight_ge (r : ℕ) : r≤positiveWeight r := by
  cases r with
  | zero => simp [positiveWeight]
  | succ r =>
    simp only [positiveWeight,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    exact Nat.lt_two_pow_self

theorem positiveWeight_subadd (r r₁ r₂ : ℕ)
    (h₁:r≤r₁+1) (h₂:r≤r₂+1) (h : r > 0 → r₁+r₂ > 0) :
    positiveWeight r ≤ positiveWeight r₁+positiveWeight r₂ := by
  by_cases hr:r=0
  · simp [hr,positiveWeight]
  by_cases hr1:r₁=0
  · have he:r=1:=by omega
    have hp:r₂>0:=by have := h (by omega);omega
    have hw:=positiveWeight_ge r₂
    rw [he,hr1]
    change 1 ≤ 0 + positiveWeight r₂
    omega
  by_cases hr2:r₂=0
  · have he:r=1:=by omega
    have hp:r₁>0:=by have := h (by omega);omega
    have hw:=positiveWeight_ge r₁
    rw [he,hr2]
    change 1 ≤ positiveWeight r₁ + 0
    omega
  simp only [positiveWeight,hr,hr1,hr2,if_false]
  exact two_pow_le_add (by omega) (by omega)

lemma markedCandidates_le_add {P : SPO α} {A : Finset α} {x y m : α}
    (h : ¬P.le y x) (hx : x∈A) :
    markedCandidates P A m ≤ markedCandidates (P.add x y) A m+1 := by
  have hs : ((maximals P A).erase m).erase x ⊆ (maximals (P.add x y) A).erase m := by
    intro v hv
    rw [Finset.mem_erase,Finset.mem_erase] at hv
    exact Finset.mem_erase.mpr ⟨hv.2.1,
      maximals_erase_subset_add h hx (Finset.mem_erase.mpr ⟨hv.1,hv.2.2⟩)⟩
  have h1:=Finset.card_le_card hs
  have h2:=Finset.pred_card_le_card_erase (s:=(maximals P A).erase m) (a:=x)
  unfold markedCandidates
  omega

lemma markedCandidates_preserved_some {P : SPO α} {A : Finset α} {x y m : α}
    (hne : x≠y) (hxy : ¬P.le x y) (hyx : ¬P.le y x)
    (hx:x∈A) (hy:y∈A) (h:markedCandidates P A m>0) :
    markedCandidates (P.add x y) A m+markedCandidates (P.add y x) A m>0 := by
  obtain ⟨v,hv⟩:=Finset.card_pos.mp h
  rw [Finset.mem_erase] at hv
  by_cases hV:v=x
  · have hvs:v≠y:=by rw [hV]; exact hne
    have hh := maximals_erase_subset_add hxy hy (Finset.mem_erase.mpr ⟨hvs,hv.2⟩)
    have hcard:0<markedCandidates (P.add y x) A m :=
      Finset.card_pos.mpr ⟨v,Finset.mem_erase.mpr ⟨hv.1,hh⟩⟩
    omega
  · have hh := maximals_erase_subset_add hyx hx (Finset.mem_erase.mpr ⟨hV,hv.2⟩)
    have hcard:0<markedCandidates (P.add x y) A m :=
      Finset.card_pos.mpr ⟨v,Finset.mem_erase.mpr ⟨hv.1,hh⟩⟩
    omega

noncomputable def markedPsiA (P : SPO α) (A : Finset α) (m : α) : ℕ := by
  classical
  exact if IsDownSet P A ∧ m∈A then positiveWeight (markedCandidates P A m) else 0

lemma markedPsiA_keep {P : SPO α} {A : Finset α} {x y m : α}
    (h : ¬P.le y x) (hA : IsDownSet P A) (hy : y∉A) :
    markedPsiA (P.add x y) A m=markedPsiA P A m := by
  classical
  have hA' : IsDownSet (P.add x y) A := (isDownSet_add_iff h hA).2 fun h=>absurd h hy
  simp only [markedPsiA,hA,hA',true_and,markedCandidates,maximals_add_of_not_mem h hA hy]

lemma markedPsiA_world {P : SPO α} {A : Finset α} {x y m : α}
    (hne:x≠y) (hxy:¬P.lt x y) (hyx:¬P.lt y x) (hA:IsDownSet P A) :
    markedPsiA P A m+(if x∉A ∧ y∉A then markedPsiA P A m else 0) ≤
      markedPsiA (P.add x y) A m+markedPsiA (P.add y x) A m := by
  classical
  have h1 := not_le_of_incomp hne hyx
  have h2 := not_le_of_incomp hne.symm hxy
  by_cases hx:x∈A <;> by_cases hy:y∈A
  · simp only [hx,hy,not_true_eq_false,false_and,if_false,add_zero]
    have hA1 : IsDownSet (P.add x y) A := (isDownSet_add_iff h1 hA).2 fun _=>hx
    have hA2 : IsDownSet (P.add y x) A := (isDownSet_add_iff h2 hA).2 fun _=>hy
    by_cases hm:m∈A
    · simp only [markedPsiA,hA,hA1,hA2,hm,and_self,if_true]
      exact positiveWeight_subadd _ _ _ (markedCandidates_le_add h1 hx)
        (markedCandidates_le_add h2 hy)
        (markedCandidates_preserved_some hne h2 h1 hx hy)
    · simp [markedPsiA,hm]
  · simp [hx,hy,markedPsiA_keep h1 hA hy]
  · simp [hx,hy,markedPsiA_keep h2 hA hx]
  · simp [hx,hy,markedPsiA_keep h1 hA hy,markedPsiA_keep h2 hA hx]

noncomputable def markedDualFG (P : SPO α) (i : ℕ) (m : α) : ℕ :=
  ∑ A∈Down P i, markedPsiA P A m

lemma markedDual_add_eq (P : SPO α) (x y m : α) (i : ℕ) :
    markedDualFG (P.add x y) i m = ∑ A∈Down P i, markedPsiA (P.add x y) A m := by
  classical
  unfold markedDualFG
  rw [Down_add,Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA:IsDownSet (P.add x y) A
  · simp [hA]
  · simp [hA,markedPsiA]

theorem markedDual_add_ge (P : SPO α) (i : ℕ) (x y m : α)
    (hne:x≠y) (hxy:¬P.lt x y) (hyx:¬P.lt y x) :
    markedDualFG P i m +
      ∑ A∈(Down P i).filter (fun A=>x∉A∧y∉A), markedPsiA P A m ≤
      markedDualFG (P.add x y) i m+markedDualFG (P.add y x) i m := by
  classical
  rw [markedDual_add_eq,markedDual_add_eq,Finset.sum_filter,←Finset.sum_add_distrib]
  unfold markedDualFG
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun A hA=>markedPsiA_world hne hxy hyx (mem_Down.1 hA).1

#print axioms markedDual_add_ge
end LB
