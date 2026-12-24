import RefutationStep
import RankDual
namespace SelectionProjection

/-- The verified single-pair lower-bound certificate suffices for the
entire unrestricted sixteen-key lower bound. Rank 7 is zero-based (eighth).
The hypothesis is the remaining computer-checked lower certificate, not an
axiom; the implication itself is checked by Lean. -/
theorem root16_no28_of_singlePair_no27
    (hPair : ¬ ∃ t : Tree 16,
      selectsWithin t (leftBranch (fun _ _ => False) 0 1) 7 27) :
    ¬ ∃ t : Tree 16, selectsWithin t (fun _ _ => False) 7 28 := by
  classical
  apply refutation_step (fun _ _ : Fin 16 => False) 7 27
  · intro x hLeaf
    let f : Equiv.Perm (Fin 16) := Equiv.swap x 0
    let v : Fin 16 → ℕ := fun i => (f i).val
    have hv : Function.Injective v := by
      intro i j h
      apply f.injective
      exact Fin.ext h
    have hx : v x = 0 := by simp [v, f]
    have h := hLeaf v hv (by simp)
    have h' := h.1
    simp [Tree.run, hx] at h'
  · intro x y hne _ _
    left
    rintro ⟨t, ht⟩
    let g : Equiv.Perm (Fin 16) := Equiv.swap x 0
    let z := g y
    have hg : g x = 0 := by simp [g]
    have hz : z ≠ 0 := by
      intro hz0
      apply hne
      apply g.injective
      simpa [z, hg, hz0]
    let f : Equiv.Perm (Fin 16) := g.trans (Equiv.swap z 1)
    have hx : f x = 0 := by
      change Equiv.swap z 1 (g x) = 0
      rw [hg]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hz) (by decide)
    have hy : f y = 1 := by
      change Equiv.swap z 1 z = 1
      exact Equiv.swap_apply_left _ _
    apply hPair
    refine ⟨t.rename f, selectsWithin_rename t f _ _ 7 27 ?_ ht⟩
    intro i j hij
    rcases hij with h | ⟨rfl, rfl⟩
    · exact False.elim h
    · exact Or.inr ⟨hx,hy⟩

/-- Reverse ordering gives the identical lower bound for ninth selection. -/
theorem root16_both_no28_of_singlePair_no27
    (hPair : ¬ ∃ t : Tree 16,
      selectsWithin t (leftBranch (fun _ _ => False) 0 1) 7 27) :
    (¬ ∃ t : Tree 16, selectsWithin t (fun _ _ => False) 7 28) ∧
    (¬ ∃ t : Tree 16, selectsWithin t (fun _ _ => False) 8 28) := by
  refine ⟨root16_no28_of_singlePair_no27 hPair, ?_⟩
  intro h
  have e := rank_dual_iff (fun _ _ : Fin 16 => False) 8 28 (by decide)
  apply root16_no28_of_singlePair_no27 hPair
  simpa using e.mp h

#print axioms root16_no28_of_singlePair_no27
#print axioms root16_both_no28_of_singlePair_no27
end SelectionProjection
