import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
namespace SignedColour.Midpoint

def neg (a : Fin 3) : Fin 3 := 0 - a

def colourAt (h t : Fin 3) (s : Bool) : Fin 3 := neg h + if s then neg t else t

def signed (t : Fin 3) (s : Bool) : Fin 3 := if s then neg t else t

/-- On an edge between antipodal pairs, the only two constraints are
'centers equal and signed differences unequal' or the reverse. -/
theorem edge_iff (h g t u : Fin 3) (s : Bool) :
    (∀ b : Bool, colourAt h t b ≠ colourAt g u (b != s)) ↔
      (h ≠ g ↔ t = signed u s) := by
  fin_cases h <;> fin_cases g <;> fin_cases t <;> fin_cases u <;> cases s <;>
    simp [colourAt, signed, neg, Bool.forall_bool]

/-- The coordinate transformation is bijective. -/
theorem encode (a b : Fin 3) :
    colourAt (a+b) (a+(a+b)) false = a ∧ colourAt (a+b) (a+(a+b)) true = b := by
  fin_cases a <;> fin_cases b <;> decide

theorem inverse (h t : Fin 3) :
    colourAt h t false + colourAt h t true = h ∧
    colourAt h t false + (colourAt h t false + colourAt h t true) = t := by
  fin_cases h <;> fin_cases t <;> decide

/-- A rainbow triangle has zero sum in the ternary field. -/
theorem triangle (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    a+b+c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> decide

/-- Zero sum is exactly monochromatic or rainbow. -/
theorem triangle_sum (a b c : Fin 3) :
    a+b+c = 0 ↔ (a = b ∧ b = c) ∨ (a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

#print axioms edge_iff
#print axioms encode
#print axioms inverse
#print axioms triangle
#print axioms triangle_sum
end SignedColour.Midpoint

namespace SignedColour.Midpoint
/-- Exact midpoint/difference coordinates for every signed double cover. -/
theorem lift_iff {V : Type*} (E : V → V → Bool → Prop) :
    (∃ c : V → Bool → Fin 3, ∀ i j s, E i j s → ∀ b, c i b ≠ c j (b != s)) ↔
    ∃ h t : V → Fin 3, ∀ i j s, E i j s → (h i ≠ h j ↔ t i = signed (t j) s) := by
  constructor
  · rintro ⟨c,hc⟩
    let h := fun i => c i false + c i true
    let t := fun i => c i false + h i
    refine ⟨h,t,?_⟩
    intro i j s e
    apply (edge_iff _ _ _ _ _).mp
    have eq (i : V) (b : Bool) : colourAt (h i) (t i) b = c i b := by
      cases b
      · exact (encode _ _).1
      · exact (encode _ _).2
    intro b
    rw [eq,eq]
    exact hc i j s e b
  · rintro ⟨h,t,he⟩
    exact ⟨fun i b => colourAt (h i) (t i) b, fun i j s e => (edge_iff _ _ _ _ _).mpr (he i j s e)⟩

/-- Balanced triangle: all three edges select the same coordinate. -/
theorem triangle_types {A B : Type*} (a b c : A) (x y z : B)
    (e₁ : a ≠ b ↔ x = y) (e₂ : b ≠ c ↔ y = z) (e₃ : c ≠ a ↔ z = x) :
    (a ≠ b ↔ b ≠ c) ∧ (b ≠ c ↔ c ≠ a) := by
  classical
  by_cases ab : a = b <;> by_cases bc : b = c <;> by_cases ca : c = a <;>
    grind

/-- Balanced quadrilateral: the number of midpoint-changing edges is even. -/
theorem quad_types {A B : Type*} [DecidableEq A] (a b c d : A) (w x y z : B)
    (e₁ : a ≠ b ↔ w = x) (e₂ : b ≠ c ↔ x = y)
    (e₃ : c ≠ d ↔ y = z) (e₄ : d ≠ a ↔ z = w) :
    ((if a ≠ b then 1 else 0) + (if b ≠ c then 1 else 0) +
      (if c ≠ d then 1 else 0) + (if d ≠ a then 1 else 0) : Nat) % 2 = 0 := by
  by_cases ab : a = b <;> by_cases bc : b = c <;> by_cases cd : c = d <;> by_cases da : d = a <;>
    grind

#print axioms lift_iff
#print axioms triangle_types
#print axioms quad_types
end SignedColour.Midpoint
