import Mathlib.Data.Nat.Digits.Div
import Lean.Elab.Tactic.Omega

namespace FivePowerDigits

theorem fivePower_mod3 (n : ℕ) : 5^n%3=1 ∨ 5^n%3=2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

theorem no_tie (n : ℕ) :
    (Nat.digits 10 (5^(n+1))).sum ≠ (Nat.digits 10 (5^n)).sum := by
  intro he
  have h1 := Nat.modEq_three_digits_sum (5^n)
  have h2 := Nat.modEq_three_digits_sum (5^(n+1))
  unfold Nat.ModEq at h1 h2
  rw [he] at h2
  have H := h2.trans h1.symm
  rw [pow_succ,Nat.mul_mod] at H
  rcases fivePower_mod3 n with h|h <;> rw [h] at H <;> omega

end FivePowerDigits
#print axioms FivePowerDigits.no_tie
