-- The precise bounded-width *class* predicate from R1.H2.
-- This is not the lower-bound theorem on numbers of classes.
import GridIntegerBridge

namespace ChessboardH2
open ChessboardGrid
abbrev NatPt := ℕ × ℕ

def toInt (p : NatPt) : ChessboardMixed.Pt := ((p.1:ℤ),(p.2:ℤ))

def ClassGood (n : ℕ) (S : Finset NatPt) : Prop :=
  ∃ A B : ℤ, 0< |A|+|B| ∧ |A|+|B|≤4*(n:ℤ) ∧
    ∀ p∈S, ∀ q∈S, A*((p.1:ℤ)-q.1)+B*((p.2:ℤ)-q.2)< |A|+|B|

theorem class_good_iff_width (n : ℕ) (S : Finset NatPt) :
    ClassGood n S ↔ WidthGood n (S.image toInt) := by
  constructor
  · rintro ⟨A,B,hA,hB,hW⟩
    refine ⟨A,B,hA,hB,?_⟩
    intro p hp q hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    exact hW u hu v hv
  · rintro ⟨A,B,hA,hB,hW⟩
    refine ⟨A,B,hA,hB,?_⟩
    intro p hp q hq
    exact hW (toInt p) (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
       (toInt q) (Finset.mem_image.mpr ⟨q,hq,rfl⟩)

theorem class_good_iff_obstructions {n : ℕ} (hn : 1≤n)
    (S : Finset NatPt) (hS : ∀ p∈S, p.1≤n ∧ p.2≤n) :
    ClassGood n S ↔ NoBad (S.image toInt) ∧ ¬ ThinRect (S.image toInt) := by
  rw [class_good_iff_width]
  apply width_iff_no_obstructions hn
  intro p hp q hq
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
  have hu' := hS u hu
  have hv' := hS v hv
  dsimp [toInt]
  constructor <;> rw [abs_le] <;> omega

/-- A precise replacement of the line-class predicate, for finite families
whose members lie in an n-by-n integer grid. In particular, this applies
to H2's board cover, with its stronger lower coordinate bound 1. -/
theorem family_class_good_iff {n : ℕ} (hn : 1≤n)
    (F : Finset (Finset NatPt))
    (hF : ∀ S∈F, ∀ p∈S, p.1≤n ∧ p.2≤n) :
    (∀ S∈F, ClassGood n S) ↔
      (∀ S∈F, NoBad (S.image toInt) ∧ ¬ ThinRect (S.image toInt)) := by
  constructor
  · intro h S hS
    exact (class_good_iff_obstructions hn S (hF S hS)).1 (h S hS)
  · intro h S hS
    exact (class_good_iff_obstructions hn S (hF S hS)).2 (h S hS)

end ChessboardH2
#print axioms ChessboardH2.family_class_good_iff
