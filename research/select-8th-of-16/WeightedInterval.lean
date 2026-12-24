import IntervalChild
namespace LB
open Finset
variable {α:Type*} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 200000000
set_option linter.unusedSectionVars false

noncomputable def intervalPenalty (w:α→ℕ) (t:IntervalToken α):ℕ :=
  ∑ m∈intervalSet t.1 0,w m

theorem intervalPenalty_le_total (w:α→ℕ) (t:IntervalToken α):
    intervalPenalty w t≤∑ m:α,w m := by
  classical
  unfold intervalPenalty
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _=>Nat.zero_le _

abbrev WeightedIntervalToken (α:Type*) := IntervalToken α × ℕ

noncomputable def weightedIntervalTokens (P:SPO α) (k:ℕ) (w:α→ℕ):Finset (WeightedIntervalToken α) := by
  classical
  exact (intervalTokens P k ×ˢ range (2^(∑ m:α,w m))).filter
    fun t=>t.2<2^(intervalPenalty w t.1)

theorem mem_weightedIntervalTokens {P:SPO α} {k:ℕ} {w:α→ℕ} {t:WeightedIntervalToken α}:
    t∈weightedIntervalTokens P k w ↔
      t.1∈intervalTokens P k ∧ t.2<2^(intervalPenalty w t.1) := by
  classical
  simp only [weightedIntervalTokens,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  constructor
  · rintro ⟨⟨h,_⟩,ha⟩
    exact ⟨h,ha⟩
  · rintro ⟨h,ha⟩
    exact ⟨⟨h,ha.trans_le (Nat.pow_le_pow_right (by decide) (intervalPenalty_le_total w t.1))⟩,ha⟩

noncomputable def weightedIntervalMap (x y:α) (t:WeightedIntervalToken α):
    WeightedIntervalToken α ⊕ WeightedIntervalToken α :=
  match intervalMap x y t.1 with
  | .inl u=>.inl (u,t.2)
  | .inr u=>.inr (u,t.2)

noncomputable def weightedIntervalUnmap (x y:α):
    WeightedIntervalToken α ⊕ WeightedIntervalToken α→WeightedIntervalToken α
  | .inl t=>(intervalUnmap x y (.inl t.1),t.2)
  | .inr t=>(intervalUnmap x y (.inr t.1),t.2)

theorem weightedIntervalMap_leftInverse {P:SPO α} {k:ℕ} {t:WeightedIntervalToken α}
    {x y:α} (hne:x≠y) (ht:IntervalValid P k t.1):
    weightedIntervalUnmap x y (weightedIntervalMap x y t)=t := by
  have h:=intervalMap_leftInverse ht hne
  unfold weightedIntervalMap
  split
  · rename_i u hu
    rw [hu] at h
    exact Prod.ext h rfl
  · rename_i u hu
    rw [hu] at h
    exact Prod.ext h rfl

theorem intervalPenalty_monotone_map (w:α→ℕ) (t:IntervalToken α) (x y:α):
    match intervalMap x y t with
    | .inl u=>intervalPenalty w t≤intervalPenalty w u
    | .inr u=>intervalPenalty w t≤intervalPenalty w u := by
  classical
  cases he:intervalMap x y t with
  | inl u=>
    unfold intervalPenalty
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      have h:=intervalMap_preserves_low (x:=x) (y:=y) (t:=t) (m:=z) (mem_intervalSet.mp hz)
      rw [he] at h
      exact mem_intervalSet.mpr h
    · intro z _ _;exact Nat.zero_le _
  | inr u=>
    unfold intervalPenalty
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      have h:=intervalMap_preserves_low (x:=x) (y:=y) (t:=t) (m:=z) (mem_intervalSet.mp hz)
      rw [he] at h
      exact mem_intervalSet.mpr h
    · intro z _ _;exact Nat.zero_le _

theorem weightedIntervalTokens_subadd (P:SPO α) (k:ℕ) (w:α→ℕ) (x y:α)
    (hne:x≠y) (hxy:¬P.le y x) (hyx:¬P.le x y):
    (weightedIntervalTokens P k w).card≤
      (weightedIntervalTokens (P.add x y) k w).card+
      (weightedIntervalTokens (P.add y x) k w).card := by
  classical
  rw [←Finset.card_disjSum]
  apply Finset.card_le_card_of_injOn (weightedIntervalMap x y)
  · intro t ht
    obtain ⟨ht,hclone⟩:=mem_weightedIntervalTokens.mp ht
    have hv:=intervalMap_valid (mem_intervalTokens.mp ht) hne hxy hyx
    have hp:=intervalPenalty_monotone_map w t.1 x y
    unfold weightedIntervalMap
    split
    · rename_i u he
      rw [he] at hv hp
      obtain ⟨v,hv,hh⟩|⟨v,hv,hh⟩:=Finset.mem_disjSum.mp hv
      · cases hh
        exact Finset.mem_disjSum.mpr (Or.inl ⟨(u,t.2),mem_weightedIntervalTokens.mpr
          ⟨hv,hclone.trans_le (Nat.pow_le_pow_right (by decide) hp)⟩,rfl⟩)
      · contradiction
    · rename_i u he
      rw [he] at hv hp
      obtain ⟨v,hv,hh⟩|⟨v,hv,hh⟩:=Finset.mem_disjSum.mp hv
      · contradiction
      · cases hh
        exact Finset.mem_disjSum.mpr (Or.inr ⟨(u,t.2),mem_weightedIntervalTokens.mpr
          ⟨hv,hclone.trans_le (Nat.pow_le_pow_right (by decide) hp)⟩,rfl⟩)
  · intro t ht u hu he
    have h1:=weightedIntervalMap_leftInverse hne (mem_intervalTokens.mp (mem_weightedIntervalTokens.mp ht).1)
    have h2:=weightedIntervalMap_leftInverse hne (mem_intervalTokens.mp (mem_weightedIntervalTokens.mp hu).1)
    rw [he,h2] at h1
    exact h1.symm

#print axioms weightedIntervalTokens_subadd
end LB
