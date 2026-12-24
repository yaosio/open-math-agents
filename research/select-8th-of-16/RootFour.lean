import RootSkeleton
import MatchingOpening
namespace SelectionProjection.Certificate.General

/-- The one-pair projected lower claim is redundant: it follows from the
unrestricted 15-key median bound by outcome-independent first comparison. -/
theorem a2_of_a4 (h4 : a4.Sound) : a2.Sound := by
  have h : ¬ ∃ t : Tree 15, selectsWithin t (fun _ _ => False) 7 26 := by
    apply noSelection_weaken (P:=fun _ _ => False) (Q:=rel (decode a4.n a4.rows))
    · intro i j H
      exact H.elim
    · exact h4
  have hp := singleton_pair_transfer (fun (_ _ : Fin 15) => False) 0 1
    (by decide) (by simp) (by simp) 7 25 h
  apply noSelection_weaken (Q:=leftBranch (fun _ _ => False) 0 1) _ hp
  intro i j hij
  change (decode 15 a2.rows) i j = true at hij
  -- The bit matrix has exactly one known comparison.
  have hmatrix : ∀ x y : Fin 15, (decode 15 a2.rows) x y = true → x=0 ∧ y=1 := by decide +kernel
  exact Or.inr (hmatrix i j hij)

theorem no28_from_four (h0 : a0.Sound) (h1 : a1.Sound)
    (h3 : a3.Sound) (h4 : a4.Sound) :
    ¬ ∃ t : LTSSelect16Statement.Tree, t.Selects8 ∧ t.depth ≤ 28 := by
  apply no28_conditional
  intro q hq
  have hh : q=a0 ∨ q=a1 ∨ q=a2 ∨ q=a3 ∨ q=a4 := by simpa [assumptions] using hq
  rcases hh with rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact a2_of_a4 h4
  · exact h3
  · exact h4

#print axioms no28_from_four
end SelectionProjection.Certificate.General
