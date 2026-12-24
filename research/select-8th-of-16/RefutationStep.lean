import SymmetricOpening
namespace SelectionProjection

/-- Providing more comparisons as known facts cannot make selection harder. -/
theorem selectsWithin_strengthen {n : ℕ} {t : Tree n}
    {P Q : Fin n → Fin n → Prop} {k b : ℕ}
    (hPQ : ∀ i j, P i j → Q i j) (h : selectsWithin t P k b) :
    selectsWithin t Q k b := by
  intro v hv hQ
  exact h v hv (fun i j hp => hQ i j (hPQ i j hp))

theorem noSelection_weaken {n : ℕ} {P Q : Fin n → Fin n → Prop}
    {k b : ℕ} (hPQ : ∀ i j, P i j → Q i j)
    (hQ : ¬ ∃ t : Tree n, selectsWithin t Q k b) :
    ¬ ∃ t : Tree n, selectsWithin t P k b := by
  rintro ⟨t,ht⟩
  exact hQ ⟨t, selectsWithin_strengthen hPQ ht⟩

/-- One checked refutation child per incomparable pair is sufficient.
Comparisons whose result is already known and self-comparisons may
be discarded without spending any budget. This is independent of
the order used to search or enumerate the pairs. -/
theorem refutation_step {n : ℕ} (P : Fin n → Fin n → Prop) (k b : ℕ)
    (hLeaf : ∀ x : Fin n, ¬ selectsWithin (.leaf x) P k (b+1))
    (hPair : ∀ x y : Fin n, x ≠ y → ¬ P x y → ¬ P y x →
      (¬ ∃ t : Tree n, selectsWithin t (leftBranch P x y) k b) ∨
      (¬ ∃ t : Tree n, selectsWithin t (leftBranch P y x) k b)) :
    ¬ ∃ t : Tree n, selectsWithin t P k (b+1) := by
  rintro ⟨t,ht⟩
  induction t with
  | leaf x => exact hLeaf x ht
  | cmp x y a c ihA ihC =>
    by_cases he : x=y
    · subst y
      apply ihC
      intro v hv hp
      obtain ⟨hr,hc⟩ := ht v hv hp
      simp only [Tree.run,Tree.trace,lt_irrefl,if_false,List.length_cons] at hr hc
      exact ⟨hr,by omega⟩
    by_cases hxy : P x y
    · apply ihA
      intro v hv hp
      obtain ⟨hr,hc⟩ := ht v hv hp
      simp only [Tree.run,Tree.trace,hp x y hxy,if_true,List.length_cons] at hr hc
      exact ⟨hr,by omega⟩
    by_cases hyx : P y x
    · apply ihC
      intro v hv hp
      obtain ⟨hr,hc⟩ := ht v hv hp
      have hn := not_lt_of_ge (Nat.le_of_lt (hp y x hyx))
      simp only [Tree.run,Tree.trace,hn,if_false,List.length_cons] at hr hc
      exact ⟨hr,by omega⟩
    rcases hPair x y he hxy hyx with hA|hC
    · apply hA
      refine ⟨a,?_⟩
      intro v hv hp
      obtain ⟨hr,hc⟩ := ht v hv (fun i j hij=>hp i j (Or.inl hij))
      have hh:=hp x y (Or.inr ⟨rfl,rfl⟩)
      simp only [Tree.run,Tree.trace,hh,if_true,List.length_cons] at hr hc
      exact ⟨hr,by omega⟩
    · apply hC
      refine ⟨c,?_⟩
      intro v hv hp
      obtain ⟨hr,hc⟩ := ht v hv (fun i j hij=>hp i j (Or.inl hij))
      have hh:=not_lt_of_ge (Nat.le_of_lt (hp y x (Or.inr ⟨rfl,rfl⟩)))
      simp only [Tree.run,Tree.trace,hh,if_false,List.length_cons] at hr hc
      exact ⟨hr,by omega⟩


/-- Any collection of rigorous first-move exclusions, whether proved
by a hard child, a tight projection, or another theorem, can be
combined to refute an entire comparison state. -/
theorem noSelection_of_forbidden_first {n : ℕ}
    (P : Fin n → Fin n → Prop) (k b : ℕ)
    (hLeaf : ∀ x : Fin n, ¬ selectsWithin (.leaf x) P k (b+1))
    (hForbidden : ∀ x y : Fin n, x ≠ y → ¬ P x y → ¬ P y x →
      ∀ a c : Tree n, ¬ selectsWithin (.cmp x y a c) P k (b+1)) :
    ¬ ∃ t : Tree n, selectsWithin t P k (b+1) := by
  classical
  apply refutation_step P k b hLeaf
  intro x y hne hxy hyx
  by_cases hA : ∃ a : Tree n, selectsWithin a (leftBranch P x y) k b
  · right
    rintro ⟨c,hc⟩
    obtain ⟨a,ha⟩ := hA
    exact hForbidden x y hne hxy hyx a c (selectsWithin_join P x y hne a c k b ha hc)
  · exact Or.inl hA

#print axioms selectsWithin_strengthen
#print axioms noSelection_weaken
#print axioms refutation_step
#print axioms noSelection_of_forbidden_first
end SelectionProjection
