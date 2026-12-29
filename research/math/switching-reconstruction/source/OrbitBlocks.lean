import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace SwitchingOrbitBlocks
open Matrix

variable {ι R β : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- If an invertible orthogonal change of basis diagonalizes a coordinate
operator, each nonzero entry relates equal eigenvalues. -/
theorem proj_entry {U : Matrix ι ι R} (p d : ι → R)
    (hU : U * U.transpose = 1)
    (h : U.transpose * diagonal p * U = diagonal d)
    (i j : ι) : p i * U i j = U i j * d j := by
  have hh : diagonal p * U = U * diagonal d := by
    calc
      diagonal p * U = (U * U.transpose) * (diagonal p * U) := by rw [hU, one_mul]
      _ = U * (U.transpose * diagonal p * U) := by simp only [Matrix.mul_assoc]
      _ = U * diagonal d := by rw [h]
  have he := congrArg (fun A : Matrix ι ι R => A i j) hh
  simpa using he

/-- Over a domain, nonzero entries of a normalized column of U belong to
one eigenvalue class of the coordinate operator. -/
theorem proj_support [IsDomain R] {U : Matrix ι ι R} (p d : ι → R)
    (hU : U * U.transpose = 1)
    (h : U.transpose * diagonal p * U = diagonal d)
    {i j : ι} (hne : U i j ≠ 0) : p i = d j := by
  have hh := proj_entry p d hU h i j
  exact mul_right_cancel₀ hne (by simpa [mul_comm] using hh)

/-- An invertible matrix whose columns are supported in specified coordinate
blocks, and which intertwines an operator with block-constant eigenvalues,
forces the operator to be diagonal. -/
theorem block_scalar {L B : Matrix ι ι R} (f g : ι → β) (μ : β → R)
    (hL : IsUnit L)
    (hs : ∀ i j, f i ≠ g j → L i j = 0)
    (h : B * L = L * diagonal (μ ∘ g)) : B = diagonal (μ ∘ f) := by
  have he : diagonal (μ ∘ f) * L = L * diagonal (μ ∘ g) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply]
    by_cases hij : f i = g j
    · rw [hij, mul_comm]
    · simp [hs i j hij]
  obtain ⟨u, rfl⟩ := hL
  have hh : B * (u : Matrix ι ι R) = diagonal (μ ∘ f) * (u : Matrix ι ι R) := h.trans he.symm
  have hhh := congrArg (fun M : Matrix ι ι R => M * (↑u⁻¹ : Matrix ι ι R)) hh
  simpa only [Matrix.mul_assoc, Units.mul_inv, mul_one] using hhh

end SwitchingOrbitBlocks

#print axioms SwitchingOrbitBlocks.proj_support
#print axioms SwitchingOrbitBlocks.block_scalar
