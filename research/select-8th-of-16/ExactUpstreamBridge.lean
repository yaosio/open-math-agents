import DraftStatement347952
import WordRoot
namespace OMA.S_select_8th_of_16
def Tree.toSelection : Tree → SelectionProjection.Tree 16
  | .leaf k => .leaf k
  | .cmp i j yes no => .cmp i j yes.toSelection no.toSelection

theorem Tree.toSelection_run (t : Tree) (v : Fin 16 → ℕ) :
    t.toSelection.run v = t.run v := by
  induction t with
  | leaf k => rfl
  | cmp i j a b ihA ihB =>
    by_cases h : v i < v j
    · simp [toSelection, SelectionProjection.Tree.run, Tree.run, h, ihA]
    · simp [toSelection, SelectionProjection.Tree.run, Tree.run, h, ihB]

theorem Tree.toSelection_trace_le (t : Tree) (v : Fin 16 → ℕ) :
    (t.toSelection.trace v).length ≤ t.depth := by
  induction t with
  | leaf k => simp [toSelection, SelectionProjection.Tree.trace, Tree.depth]
  | cmp i j a b ihA ihB =>
    by_cases h : v i < v j
    · simp [toSelection, SelectionProjection.Tree.trace, Tree.depth, h]
      omega
    · simp [toSelection, SelectionProjection.Tree.trace, Tree.depth, h]
      omega

theorem Tree.Selects8_toSelection (t : Tree) (h : t.Selects8) (b : ℕ)
    (hd : t.depth ≤ b) :
    SelectionProjection.selectsWithin t.toSelection (fun _ _ => False) 7 b := by
  intro v hv _
  constructor
  · rw [t.toSelection_run v]
    exact h v hv
  · exact (t.toSelection_trace_le v).trans hd

theorem no28_of_checked_root (h : (⟨16,7,28,0⟩ : SelectionProjection.Certificate.WordClaim).Sound) :
    ¬ (type_of% @OMA.S_select_8th_of_16.main) := by
  rintro ⟨t,hs,hd⟩
  exact h ⟨t.toSelection, by
    intro v hv _
    exact t.Selects8_toSelection hs 28 hd v hv (by simp)⟩

#print axioms no28_of_checked_root
end OMA.S_select_8th_of_16
