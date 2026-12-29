import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace SwitchingSpectralFiber

/-- A genuine two-coordinate affine linear form cannot take only the two
values ±1 on all four choices of the two signs. This gives the 3/4 fiber
bound after conditioning on all other sign coordinates. -/
theorem four_corners {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ ((c+a+b = 1 ∨ c+a+b = -1) ∧
       (c+a-b = 1 ∨ c+a-b = -1) ∧
       (c-a+b = 1 ∨ c-a+b = -1) ∧
       (c-a-b = 1 ∨ c-a-b = -1)) := by
  rintro ⟨h₁, h₂, h₃, h₄⟩
  rcases h₁ with h₁ | h₁ <;>
    rcases h₂ with h₂ | h₂ <;>
    rcases h₃ with h₃ | h₃ <;>
    rcases h₄ with h₄ | h₄ <;>
    first | apply ha; linarith | apply hb; linarith

end SwitchingSpectralFiber

#print axioms SwitchingSpectralFiber.four_corners
