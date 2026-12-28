import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! An exact LP-dual bound for nonnegative variables. The solver need not be
trusted: its proposed nonnegative dual is checked entry by entry with exact
arithmetic. This result works for overlapping, not just disjoint constraints. -/
namespace LinearBudget
open Finset

theorem dual_bound {I J : Type} (rows : Finset I) (cols : Finset J)
    (A : I → J → ℚ) (b : I → ℚ) (c x : J → ℚ) (y : I → ℚ)
    (hx : ∀ j ∈ cols, 0 ≤ x j)
    (hy : ∀ i ∈ rows, 0 ≤ y i)
    (hrow : ∀ i ∈ rows, ∑ j ∈ cols, A i j * x j ≤ b i)
    (hcol : ∀ j ∈ cols, c j ≤ ∑ i ∈ rows, y i * A i j) :
    ∑ j ∈ cols, c j * x j ≤ ∑ i ∈ rows, y i * b i := by
  classical
  calc
    _ ≤ ∑ j ∈ cols, (∑ i ∈ rows, y i * A i j) * x j :=
      sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hcol j hj) (hx j hj))
    _ = ∑ j ∈ cols, ∑ i ∈ rows, y i * (A i j * x j) := by
      apply sum_congr rfl
      intro j hj
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      ring
    _ = ∑ i ∈ rows, ∑ j ∈ cols, y i * (A i j * x j) := by
      rw [sum_comm]
    _ = ∑ i ∈ rows, y i * (∑ j ∈ cols, A i j * x j) := by
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
    _ ≤ _ := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hrow i hi) (hy i hi))

end LinearBudget
