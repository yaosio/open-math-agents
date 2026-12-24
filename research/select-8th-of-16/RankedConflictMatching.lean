import AdaptiveRankedProjection
namespace SelectionProjection
open Finset

/-- The low/high deleted keys still needing an actual useful comparison.
A previously known relation to a key on the wrong side of the selected
key does not certify the deleted key's position. -/
noncomputable def rankedLow {n : ℕ} (D : Finset (Fin n))
    (P : Fin n → Fin n → Prop) (v : Fin n → ℕ) (e : Fin n) : Finset (Fin n) := by
  classical
  exact D.filter (fun x => ∀ y, P x y → v e < v y)

noncomputable def rankedHigh {n : ℕ} (U : Finset (Fin n))
    (P : Fin n → Fin n → Prop) (v : Fin n → ℕ) (e : Fin n) : Finset (Fin n) := by
  classical
  exact U.filter (fun x => ∀ y, P y x → v y < v e)

/-- Each disjoint strict conflict pair of low/high deletions contributes
one charge beyond the ordinary uniform charges. If a known successor of
the low key is at or below the selected key, every non-low predecessor
of the high key is strictly below it, so the high key still needs a
comparison. Otherwise the low key needs one. -/
theorem ranked_conflict_matching_count {n : ℕ} (D U X0 Y0 : Finset (Fin n))
    (P : Fin n → Fin n → Prop) (v : Fin n → ℕ) (e : Fin n)
    (hP : ∀ i j, P i j → v i < v j)
    (hD : ∀ x ∈ D, v x < v e) (hU : ∀ y ∈ U, v e < v y)
    (hX0 : X0 ⊆ D) (hY0 : Y0 ⊆ U)
    (hX : ∀ x ∈ X0, ∀ y, P x y → y ∈ U)
    (hY : ∀ x ∈ Y0, ∀ y, P y x → y ∈ D)
    (M : Finset (Fin n × Fin n))
    (hMem : ∀ p ∈ M, p.1 ∈ D ∧ p.2 ∈ U ∧ p.1 ∉ X0 ∧ p.2 ∉ Y0)
    (hInjL : ∀ p ∈ M, ∀ q ∈ M, p.1=q.1 → p=q)
    (hInjR : ∀ p ∈ M, ∀ q ∈ M, p.2=q.2 → p=q)
    (hConflict : ∀ p ∈ M, ∀ a b, P p.1 a → a ∉ U → P b p.2 → b ∉ D → P b a) :
    X0.card+Y0.card+M.card ≤ (rankedLow D P v e).card+(rankedHigh U P v e).card := by
  classical
  let X := rankedLow D P v e
  let Y := rankedHigh U P v e
  have hx : X0 ⊆ X := by
    intro x hx
    simp only [X,rankedLow,Finset.mem_filter]
    exact ⟨hX0 hx,fun y hy => hU y (hX x hx y hy)⟩
  have hy : Y0 ⊆ Y := by
    intro x hx
    simp only [Y,rankedHigh,Finset.mem_filter]
    exact ⟨hY0 hx,fun y hy => hD y (hY x hx y hy)⟩
  have hpair : ∀ p ∈ M, p.1∈X ∨ p.2∈Y := by
    intro p hp
    by_cases h : p.1∈X
    · exact Or.inl h
    · right
      obtain ⟨hd,hu,_,_⟩ := hMem p hp
      have hbad : ¬ ∀ a, P p.1 a → v e < v a := by
        intro hgood
        exact h (by simpa [X,rankedLow,hd] using hgood)
      push_neg at hbad
      obtain ⟨a,ha,hva⟩ := hbad
      simp only [Y,rankedHigh,Finset.mem_filter]
      refine ⟨hu,?_⟩
      intro b hb
      by_cases hbD : b∈D
      · exact hD b hbD
      · have haU : a∉U := fun hU' => not_lt_of_ge hva (hU a hU')
        exact lt_of_lt_of_le (hP b a (hConflict p hp a b ha haU hb hbD)) hva
  let L := M.filter (fun p => p.1∈X)
  let R := M.filter (fun p => p.1∉X)
  have hLR : L.card+R.card=M.card := by
    exact Finset.card_filter_add_card_filter_not _
  let LI := L.image Prod.fst
  let RI := R.image Prod.snd
  have hLI : LI.card=L.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    exact hInjL p ((Finset.mem_filter.mp hp).1) q ((Finset.mem_filter.mp hq).1) he
  have hRI : RI.card=R.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    exact hInjR p ((Finset.mem_filter.mp hp).1) q ((Finset.mem_filter.mp hq).1) he
  have hLX : LI⊆X := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hp).2
  have hRY : RI⊆Y := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hpM,hpX⟩ := Finset.mem_filter.mp hp
    exact (hpair p hpM).resolve_left hpX
  have hdL : Disjoint X0 LI := by
    apply Finset.disjoint_left.mpr
    intro a ha hLI'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hLI'
    exact (hMem p (Finset.mem_filter.mp hp).1).2.2.1 ha
  have hdR : Disjoint Y0 RI := by
    apply Finset.disjoint_left.mpr
    intro a ha hRI'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hRI'
    exact (hMem p (Finset.mem_filter.mp hp).1).2.2.2 ha
  have hl := Finset.card_le_card (Finset.union_subset hx hLX)
  have hr := Finset.card_le_card (Finset.union_subset hy hRY)
  rw [Finset.card_union_of_disjoint hdL,hLI] at hl
  rw [Finset.card_union_of_disjoint hdR,hRI] at hr
  change X0.card+Y0.card+M.card≤X.card+Y.card
  omega

#print axioms ranked_conflict_matching_count
end SelectionProjection
