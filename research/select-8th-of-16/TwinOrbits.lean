import SymmetricOpening
import Mathlib.Logic.Equiv.Basic
namespace SelectionProjection

/-- Keys with identical known incoming and outgoing neighborhoods
can be swapped without changing any relation. -/
theorem twin_swap_preserves {n : ℕ} (P : Fin n → Fin n → Prop)
    (x y : Fin n) (hOut : ∀ i,P x i ↔ P y i) (hIn : ∀ i,P i x ↔ P i y) :
    ∀ a b, P a b ↔ P (Equiv.swap x y a) (Equiv.swap x y b) := by
  have h1 : ∀ a b, P (Equiv.swap x y a) b ↔ P a b := by
    intro a b
    rw [Equiv.swap_apply_def]
    split_ifs with ha hb
    · subst a
      exact (hOut b).symm
    · subst a
      exact hOut b
    · rfl
  have h2 : ∀ a b, P a (Equiv.swap x y b) ↔ P a b := by
    intro a b
    rw [Equiv.swap_apply_def]
    split_ifs with ha hb
    · subst b
      exact (hIn a).symm
    · subst b
      exact hIn a
    · rfl
  intro a b
  exact ((h1 a (Equiv.swap x y b)).trans (h2 a b)).symm

/-- Branch subproblems associated with comparison pairs in the same
automorphism orbit have the same feasible comparison budgets. -/
theorem branch_orbit_iff {n : ℕ} (P : Fin n → Fin n → Prop)
    (f : Equiv.Perm (Fin n)) (hf : ∀ i j,P i j ↔ P (f i) (f j))
    (x y : Fin n) (k b : ℕ) :
    (∃ t : Tree n, selectsWithin t (leftBranch P x y) k b) ↔
    (∃ t : Tree n, selectsWithin t (leftBranch P (f x) (f y)) k b) := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t.rename f,selectsWithin_rename t f _ _ k b ?_ ht⟩
    intro i j h
    rcases h with hp|⟨rfl,rfl⟩
    · exact Or.inl ((hf i j).mp hp)
    · exact Or.inr ⟨rfl,rfl⟩
  · rintro ⟨t,ht⟩
    refine ⟨t.rename f.symm,selectsWithin_rename t f.symm _ _ k b ?_ ht⟩
    intro i j h
    rcases h with hp|⟨rfl,rfl⟩
    · exact Or.inl ((hf (f.symm i) (f.symm j)).mpr (by simpa using hp))
    · simp [leftBranch]

/-- Both opposite outcomes of one comparison are interchangeable
with both opposite outcomes of a comparison in the orbit. -/
theorem twin_comparison_orbit {n : ℕ} (P : Fin n → Fin n → Prop)
    (u v : Fin n) (hOut : ∀ i,P u i ↔ P v i) (hIn : ∀ i,P i u ↔ P i v)
    (x y : Fin n) (k b : ℕ) :
    ((∃ t : Tree n, selectsWithin t (leftBranch P x y) k b) ↔
      (∃ t : Tree n, selectsWithin t
        (leftBranch P (Equiv.swap u v x) (Equiv.swap u v y)) k b)) ∧
    ((∃ t : Tree n, selectsWithin t (leftBranch P y x) k b) ↔
      (∃ t : Tree n, selectsWithin t
        (leftBranch P (Equiv.swap u v y) (Equiv.swap u v x)) k b)) :=
  ⟨branch_orbit_iff P _ (twin_swap_preserves P u v hOut hIn) x y k b,
    branch_orbit_iff P _ (twin_swap_preserves P u v hOut hIn) y x k b⟩

#print axioms twin_swap_preserves
#print axioms branch_orbit_iff
#print axioms twin_comparison_orbit
end SelectionProjection
