import RootConditional

/-! Exact model of the proposed statement in Left to Solve PR #347952,
without the unproved `main` theorem or any placeholder. This bridge
shows that the conditional lower certificate addresses that model, with
worst-case tree depth (not merely a syntactic restriction on legal moves).
-/
namespace LTSSelect16Statement
inductive Tree where
  | leaf : Fin 16 → Tree
  | cmp : Fin 16 → Fin 16 → Tree → Tree → Tree

def Tree.depth : Tree → ℕ
  | .leaf _ => 0
  | .cmp _ _ yes no => max yes.depth no.depth + 1

def Tree.run (v : Fin 16 → ℕ) : Tree → Fin 16
  | .leaf k => k
  | .cmp i j yes no => if v i < v j then yes.run v else no.run v

def Tree.Selects8 (t : Tree) : Prop :=
  ∀ v : Fin 16 → ℕ, Function.Injective v →
    (Finset.univ.filter fun j => v j < v (t.run v)).card = 7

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

/-- Formal result in the proposed problem statement's exact model,
conditional only on the one-pair 27-budget refutation. The remaining
certificate dependency formalization is not assumed as a new axiom. -/
theorem no_28_if_pair_no27
    (hPair : ¬ ∃ t : SelectionProjection.Tree 16,
        SelectionProjection.selectsWithin t
          (SelectionProjection.leftBranch (fun _ _ => False) 0 1) 7 27) :
    ¬ ∃ t : Tree, t.Selects8 ∧ t.depth ≤ 28 := by
  rintro ⟨t, h, hd⟩
  exact SelectionProjection.root16_no28_of_singlePair_no27 hPair
    ⟨t.toSelection, t.Selects8_toSelection h 28 hd⟩

#print axioms Tree.toSelection_run
#print axioms Tree.toSelection_trace_le
#print axioms no_28_if_pair_no27
end LTSSelect16Statement
