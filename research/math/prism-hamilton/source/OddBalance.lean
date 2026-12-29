import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Int.Parity

namespace OddBalance

def alternatingSum (b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => b (n+1) - alternatingSum b n

/-- Signed incidence recurrence on a path. The extra minus sign alternates at every step. -/
theorem incidence_recurrence (x b : ℕ → ℤ)
    (h : ∀ i, b (i+1) = x (i+1) + x i) (n : ℕ) :
    alternatingSum b n = x n - (-1 : ℤ)^n * x 0 := by
  induction n with
  | zero => simp [alternatingSum]
  | succ n ih => rw [alternatingSum, h n, ih, pow_succ]; ring

/-- On an odd closed walk, the signed incidence equation uniquely forces the first edge's value. -/
theorem odd_closed_balance (x b : ℕ → ℤ)
    (h : ∀ i, b (i+1) = x (i+1) + x i) (n : ℕ)
    (hn : Odd n) (hc : x n = x 0) :
    alternatingSum b n = 2 * x 0 := by
  rw [incidence_recurrence x b h, hc, hn.neg_one_pow]; ring

/-- A prism's layer difference takes values only -1, 0, 1. Hence this local cut
    is impossible whenever the alternating exterior imbalance is not -2, 0, 2. -/
theorem odd_closed_prism_filter (x b : ℕ → ℤ)
    (h : ∀ i, b (i+1) = x (i+1) + x i) (n : ℕ)
    (hn : Odd n) (hc : x n = x 0) (hx : x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1) :
    alternatingSum b n = -2 ∨ alternatingSum b n = 0 ∨ alternatingSum b n = 2 := by
  rw [odd_closed_balance x b h n hn hc]
  rcases hx with h|h|h <;> rw [h] <;> decide

#print axioms odd_closed_prism_filter
end OddBalance
