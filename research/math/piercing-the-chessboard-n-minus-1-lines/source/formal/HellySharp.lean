import GridIntegerBridge
import Mathlib.Tactic.NormNum

namespace ChessboardGrid
open ChessboardMixed

def unitBlock : Finset Pt := {(0,0),(0,1),(1,0),(1,1)}

theorem unitBlock_not_width : ¬ WidthGood 1 unitBlock := by
  intro h
  apply (width_avoids_obstructions h).2
  refine ⟨(0,0),by decide,(1,1),by decide,by decide,by decide,by decide,by decide,?_⟩
  left; decide

theorem unitBlock_triples_width (T : Finset Pt) (hT : T⊆unitBlock)
    (hcard : T.card≤3) : WidthGood 1 T := by
  classical
  have hmissing : (0,0)∉T ∨ (0,1)∉T ∨ (1,0)∉T ∨ (1,1)∉T := by
    by_contra! h
    have hsub : unitBlock⊆T := by
      intro p hp
      simp [unitBlock] at hp
      rcases hp with rfl|rfl|rfl|rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2
    have h1 := Finset.card_le_card hsub
    have h2 : unitBlock.card=4 := by decide
    omega
  rcases hmissing with h|h|h|h
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro p hp q hq
    have hp' := hT hp
    have hq' := hT hq
    simp [unitBlock] at hp' hq'
    rcases hp' with rfl|rfl|rfl|rfl <;> rcases hq' with rfl|rfl|rfl|rfl <;>
      first | contradiction | norm_num at *
  · refine ⟨1,-1,by norm_num,by norm_num,?_⟩
    intro p hp q hq
    have hp' := hT hp
    have hq' := hT hq
    simp [unitBlock] at hp' hq'
    rcases hp' with rfl|rfl|rfl|rfl <;> rcases hq' with rfl|rfl|rfl|rfl <;>
      first | contradiction | norm_num at *
  · refine ⟨1,-1,by norm_num,by norm_num,?_⟩
    intro p hp q hq
    have hp' := hT hp
    have hq' := hT hq
    simp [unitBlock] at hp' hq'
    rcases hp' with rfl|rfl|rfl|rfl <;> rcases hq' with rfl|rfl|rfl|rfl <;>
      first | contradiction | norm_num at *
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro p hp q hq
    have hp' := hT hp
    have hq' := hT hq
    simp [unitBlock] at hp' hq'
    rcases hp' with rfl|rfl|rfl|rfl <;> rcases hq' with rfl|rfl|rfl|rfl <;>
      first | contradiction | norm_num at *

end ChessboardGrid
#print axioms ChessboardGrid.unitBlock_not_width
#print axioms ChessboardGrid.unitBlock_triples_width
