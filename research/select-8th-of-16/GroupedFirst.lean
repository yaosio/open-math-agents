import TightCheck
import FastExtra
import FusedProjectionRef
namespace SelectionProjection.Certificate
open Finset

/-- A single hard extension of the retained poset refutes every first
comparison oriented by that extension, as well as every extra skipped
comparison. The number of validated embeddings need not equal the
number of possible first comparisons. -/
theorem grouped_retained_first {n m : ℕ} {P : Matrix n} {C : CutData n m}
    {W : Matrix m} {k b c : ℕ} {i j : Fin n} {u v : Fin m}
    (hcut : projectionCheck P C k b c=true)
    (hi : C.keep i=some u) (hj : C.keep j=some v)
    (he : ∀ a d, rel (C.induced P) a d → rel W a d)
    (hw : Hard W (k-(maskSet n C.d).card) (b-c-1))
    (hcmp : W u v=true ∨ W v u=true) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel P) k b := by
  apply retainedCheck_sound hcut hi hj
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

theorem grouped_extra_first {n m : ℕ} {P : Matrix n} {C : CutData n m}
    {W : Matrix m} {k b c : ℕ} {i j : Fin n}
    (hcut : projectionCheck P C k b c=true) (hne : i≠j)
    (he : ∀ a d, rel (C.induced P) a d → rel W a d)
    (hw : Hard W (k-(maskSet n C.d).card) (b-c-1))
    (hcmp : C.extraGuardB P i j=true) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel P) k b := by
  let p := if C.fixedB i j then (i,j) else (j,i)
  simp only [CutData.extraGuardB_eq,Bool.and_eq_true,decide_eq_true_eq] at hcmp
  obtain ⟨⟨⟨hDel,hS⟩,hX⟩,hY⟩ := hcmp
  apply extraCheck_sound hcut hne hDel p
  · intro hV
    dsimp [p]
    rw [C.fixedB_eq hV]
  · exact hS
  · exact hX
  · exact hY
  · exact noSelection_weaken he hw

/-- Pull a checked hard extension back through a permutation. The
result carries an entire relation, not just a single comparison. -/
theorem grouped_pullback {m : ℕ} {P Q : Matrix m} {f : Fin m→Fin m}
    {k b : ℕ} (h : fastRenameCheck P Q f=true) (hw : Hard Q k b) :
    Hard (fun x y => Q (f x) (f y)) k b ∧
      ∀ x y, rel P x y → rel Q (f x) (f y) := by
  have hc:=h
  simp only [fastRenameCheck,Bool.and_eq_true,allFin_iff] at hc
  refine ⟨fastRenameCheck_sound (f:=f) ?_ hw,?_⟩
  · simp only [fastRenameCheck,Bool.and_eq_true,allFin_iff]
    refine ⟨hc.1,?_⟩
    intro i j
    cases Q (f i) (f j) <;> rfl
  · intro x y hp
    have hh:=hc.2 x y
    change Q (f x) (f y)=true
    simpa [show P x y=true from hp] using hh
#print axioms grouped_retained_first
#print axioms grouped_extra_first
#print axioms grouped_pullback
end SelectionProjection.Certificate
