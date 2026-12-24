import IntervalLeaf
namespace LB
open Finset
variable {α:Type*} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 200000000
set_option linter.unusedSectionVars false

noncomputable def markedIntervalTokens (P:SPO α) (k:ℕ) (m:α):Finset (IntervalToken α) := by
  classical
  exact (intervalTokens P k).filter fun t=>t.1 m=0

-- The original lower block never loses a member under the token map.
theorem intervalMap_preserves_low {t:IntervalToken α} {x y m:α}
    (hm:t.1 m=0):
    (match intervalMap x y t with | .inl u=>u.1 m=0 | .inr u=>u.1 m=0) := by
  classical
  rcases t with ⟨s,w⟩
  by_cases h:s x=1∧s y=1
  · have hmx:m≠x:=by intro he; subst m; simp_all
    have hmy:m≠y:=by intro he; subst m; simp_all
    cases w with
    | nil=>simpa [intervalMap,h] using hm
    | cons v w=>simpa [intervalMap,h,moveInterval,hmx,hmy] using hm
  · by_cases hxy:s x≤s y <;> simpa [intervalMap,h,hxy] using hm

theorem markedIntervalTokens_subadd (P:SPO α) (k:ℕ) (x y m:α)
    (hne:x≠y) (hxy:¬P.le y x) (hyx:¬P.le x y):
    (markedIntervalTokens P k m).card≤
      (markedIntervalTokens (P.add x y) k m).card+
      (markedIntervalTokens (P.add y x) k m).card := by
  classical
  rw [←Finset.card_disjSum]
  apply Finset.card_le_card_of_injOn (intervalMap x y)
  · intro t ht
    have h: t∈intervalTokens P k ∧ t.1 m=0:=Finset.mem_filter.mp ht
    have h1:=intervalMap_valid (mem_intervalTokens.mp h.1) hne hxy hyx
    have h2:=intervalMap_preserves_low (x:=x) (y:=y) h.2
    cases he:intervalMap x y t with
    | inl u=>
      rw [he] at h1 h2
      rw [Finset.mem_disjSum] at h1
      apply Finset.mem_disjSum.mpr
      obtain ⟨v,hv,hh⟩|⟨v,hv,hh⟩:=h1
      · cases hh
        exact Or.inl ⟨u,Finset.mem_filter.mpr ⟨hv,h2⟩,rfl⟩
      · contradiction
    | inr u=>
      rw [he] at h1 h2
      rw [Finset.mem_disjSum] at h1
      apply Finset.mem_disjSum.mpr
      obtain ⟨v,hv,hh⟩|⟨v,hv,hh⟩:=h1
      · contradiction
      · cases hh
        exact Or.inr ⟨u,Finset.mem_filter.mpr ⟨hv,h2⟩,rfl⟩
  · intro t ht u hu he
    have h1:=intervalMap_leftInverse (mem_intervalTokens.mp (Finset.mem_filter.mp ht).1) hne
    have h2:=intervalMap_leftInverse (mem_intervalTokens.mp (Finset.mem_filter.mp hu).1) hne
    rw [he,h2] at h1
    exact h1.symm

#print axioms markedIntervalTokens_subadd
end LB
