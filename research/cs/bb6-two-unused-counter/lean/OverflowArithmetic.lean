import Mathlib.Tactic

namespace BB6Counter

/-- If the remaining left count fits in the right gap plus one, filling the
low zero digits cannot encounter right overflow before the shifted reset. -/
theorem gap_safe (P Q b : Nat) (hP : 0 < P)
    (h : P * (2 * Q + 1) ≤ b + 1) :
    P - 1 ≤ b ∧ Q ≤ b + 1 - P := by
  have h1 : P ≤ b + 1 := by nlinarith
  have h2 : 2 * Q ≤ b + 1 - P := by
    have h3 : 2 * Q ≤ 2 * P * Q := by nlinarith
    have h4 : 2 * P * Q + P ≤ b + 1 := by nlinarith
    omega
  omega

/-- The shifted reset preserves gap safety, even though the right gap
may change dramatically. S is the positive power-of-two shift factor. -/
theorem shifted_gap_safe (P Q b S : Nat) (hP : 0 < P) (hS : 0 < S)
    (h : P * (2 * Q + 1) ≤ b + 1) :
    Q ≤ S * (4 * (b + 1 - P) + 1) := by
  have hQ := (gap_safe P Q b hP h).2
  have h1 : Q ≤ 4 * (b + 1 - P) + 1 := by omega
  have h2 : 4 * (b + 1 - P) + 1 ≤ S * (4 * (b + 1 - P) + 1) := by
    exact Nat.le_mul_of_pos_left _ hS
  omega

/-- A fourfold expansion plus three maps the original dyadic width
to exactly two more bits. A positive power-of-two shift just scales both bounds. -/
theorem width_reset (M B S : Nat) (hS : 0 < S) (lo : B ≤ M) (hi : M < 2 * B) :
    (4 * B) * S ≤ (4 * M + 3) * S ∧ (4 * M + 3) * S < (8 * B) * S := by
  constructor
  · exact Nat.mul_le_mul_right S (by omega)
  · exact Nat.mul_lt_mul_of_pos_right (by omega) hS

end BB6Counter
#print axioms BB6Counter.gap_safe
#print axioms BB6Counter.shifted_gap_safe
#print axioms BB6Counter.width_reset
