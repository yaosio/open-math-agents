import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace TwinSchur
open Matrix
abbrev F := ZMod 2

def swap2 : Matrix (Fin 2) (Fin 2) F := fun i j => if i = j then 0 else 1

variable {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- Products across equal copies cancel in characteristic two. -/
theorem equalCopies_mul_zero (B : Matrix (Fin 2) n F) (C : Matrix n (Fin 2) F)
    (hB : ∀ j, B 0 j = B 1 j) (hC : ∀ i, C i 0 = C i 1) : C * B = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply, hB, hC]
  ring_nf
  rw [show (2 : F) = 0 by decide, mul_zero]

/-- Two equal external copies with the identity principal block may be deleted. -/
theorem det_identity_twins (B : Matrix (Fin 2) n F) (C : Matrix n (Fin 2) F)
    (D : Matrix n n F) (hB : ∀ j, B 0 j = B 1 j) (hC : ∀ i, C i 0 = C i 1) :
    (fromBlocks 1 B C D).det = D.det := by
  rw [det_fromBlocks_one₁₁, equalCopies_mul_zero B C hB hC, sub_zero]

/-- The off-diagonal exchange block also has determinant one and preserves equal rows. -/
theorem swap2_sq : swap2 * swap2 = 1 := by decide

theorem swap2_det : swap2.det = 1 := by decide

omit [Fintype n] [DecidableEq n] in
theorem swap2_mul (B : Matrix (Fin 2) n F) (hB : ∀ j, B 0 j = B 1 j) :
    swap2 * B = B := by
  ext i j
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, swap2, hB]

/-- Two equal external copies with the off-diagonal exchange block may be deleted. -/
theorem det_exchange_twins (B : Matrix (Fin 2) n F) (C : Matrix n (Fin 2) F)
    (D : Matrix n n F) (hB : ∀ j, B 0 j = B 1 j) (hC : ∀ i, C i 0 = C i 1) :
    (fromBlocks swap2 B C D).det = D.det := by
  let : Invertible swap2 := ⟨swap2, swap2_sq, swap2_sq⟩
  rw [det_fromBlocks₁₁, swap2_det, one_mul]
  change (D - C * swap2 * B).det = D.det
  rw [Matrix.mul_assoc, swap2_mul B hB, equalCopies_mul_zero B C hB hC, sub_zero]

#print axioms det_identity_twins
#print axioms det_exchange_twins
end TwinSchur
