import GroupedFirst
import BlockTightCheck
namespace SelectionProjection.Certificate
open Finset
/-- A single hard extension of the retained poset refutes every first
comparison oriented by that extension, as well as every extra skipped
comparison. The number of validated embeddings need not equal the
number of possible first comparisons. -/
theorem grouped_retained_first_blocks {n m : ℕ} {P : Matrix n} {C : CutData n m}
    {W : Matrix m} {k b c : ℕ} {i j : Fin n} {u v : Fin m}
    (hcut : BlockProjectionValid P C k b c)
    (hi : C.keep i=some u) (hj : C.keep j=some v)
    (he : ∀ a d, rel (C.induced P) a d → rel W a d)
    (hw : Hard W (k-(maskSet n C.d).card) (b-c-1))
    (hcmp : W u v=true ∨ W v u=true) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel P) k b := by
  apply blockRetainedCheck_sound hcut hi hj
  rcases hcmp with h|h
  · left
    apply hardAddEdge_of_raw
    apply noSelection_weaken (Q:=rel W) _ hw
    intro x y hxy
    change (C.induced P x y || (x == u && y == v))=true at hxy
    simp only [Bool.or_eq_true] at hxy
    rcases hxy with hh|hh
    · exact he x y hh
    · simp only [Bool.and_eq_true,beq_iff_eq] at hh
      obtain ⟨rfl,rfl⟩:=hh
      exact h
  · right
    apply hardAddEdge_of_raw
    apply noSelection_weaken (Q:=rel W) _ hw
    intro x y hxy
    change (C.induced P x y || (x == v && y == u))=true at hxy
    simp only [Bool.or_eq_true] at hxy
    rcases hxy with hh|hh
    · exact he x y hh
    · simp only [Bool.and_eq_true,beq_iff_eq] at hh
      obtain ⟨rfl,rfl⟩:=hh
      exact h

theorem grouped_extra_first_blocks {n m : ℕ} {P : Matrix n} {C : CutData n m}
    {W : Matrix m} {k b c : ℕ} {i j : Fin n}
    (hcut : BlockProjectionValid P C k b c) (hne : i≠j)
    (he : ∀ a d, rel (C.induced P) a d → rel W a d)
    (hw : Hard W (k-(maskSet n C.d).card) (b-c-1))
    (hcmp : C.extraGuardB P i j=true) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel P) k b := by
  let p := if C.fixedB i j then (i,j) else (j,i)
  simp only [CutData.extraGuardB_eq,Bool.and_eq_true,decide_eq_true_eq] at hcmp
  obtain ⟨⟨⟨hDel,hS⟩,hX⟩,hY⟩ := hcmp
  apply blockExtraCheck_sound hcut hne hDel p
  · intro hV
    dsimp [p]
    rw [C.fixedB_eq hV]
  · exact hS
  · exact hX
  · exact hY
  · exact noSelection_weaken he hw

#print axioms grouped_retained_first_blocks
#print axioms grouped_extra_first_blocks
end SelectionProjection.Certificate
