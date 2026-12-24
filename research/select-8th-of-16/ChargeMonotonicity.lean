import ProjectionCheck
namespace SelectionProjection.Certificate
open Finset

/-- Enlarging the deleted lower and upper sets cannot remove any
previously chargeable vertex. The projection may acquire additional
charges when a formerly retained neighbour is forced above or below
the target rank. Cut validity itself is checked separately. -/
theorem cut_charge_mono {n m m' : ℕ} (P : Matrix n)
    (C : CutData n m) (C' : CutData n m')
    (hD : maskSet n C.d ⊆ maskSet n C'.d)
    (hU : maskSet n C.u ⊆ maskSet n C'.u) :
    (C.X P).card+(C.Y P).card ≤ (C'.X P).card+(C'.Y P).card := by
  have hx : C.X P ⊆ C'.X P := by
    intro i hi
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hD hm,fun j hj=>hU (hp j hj)⟩
  have hy : C.Y P ⊆ C'.Y P := by
    intro i hi
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hU hm,fun j hj=>hD (hp j hj)⟩
  exact Nat.add_le_add (Finset.card_le_card hx) (Finset.card_le_card hy)

#print axioms cut_charge_mono
end SelectionProjection.Certificate
