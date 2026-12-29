import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.ZMod.Basic

namespace RankRepair
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {F : Type} [Field F]

/-- A square invertible cross block makes the zero-diagonal block matrix
nonsingular, regardless of the other diagonal block. -/
theorem cross_block_det_ne_zero (X U : Matrix n n F) (hX : X.det ≠ 0) :
    (fromBlocks (0 : Matrix n n F) X X.transpose U).det ≠ 0 := by
  let P : Matrix (n ⊕ n) (n ⊕ n) F := fromBlocks 0 1 1 0
  have h : (fromBlocks (0 : Matrix n n F) X X.transpose U) * P =
      fromBlocks X 0 U X.transpose := by
    simp [P, Matrix.fromBlocks_multiply]
  intro hzero
  have hnonzero : (fromBlocks X (0 : Matrix n n F) U X.transpose).det ≠ 0 := by
    rw [det_fromBlocks_zero₁₂, det_transpose]
    exact mul_ne_zero hX hX
  apply hnonzero
  rw [← h, det_mul, hzero, zero_mul]

#print axioms cross_block_det_ne_zero
end RankRepair
