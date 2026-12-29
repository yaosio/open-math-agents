import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
open Finset

namespace PeriodicBarrier

/-- Crossing a period boundary when the first J residues of each period are
forbidden requires a long jump, paying at least J per boundary crossed. -/
theorem oneJump {P J a b : ℕ} (hJ : J ≤ P) (hP : 0 < P)
    (_ha : J ≤ a % P) (hb : J ≤ b % P) (hab : a ≤ b) :
    J * (b / P - a / P) ≤
      if J + 1 ≤ b - a then b - a else 0 := by
  let d := b / P - a / P
  have hdv : a / P ≤ b / P := Nat.div_le_div_right hab
  by_cases hd : d = 0
  · change J * d ≤ _
    simp [hd]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hdecomp : b / P = a / P + (d - 1) + 1 := by
      dsimp [d] at *
      omega
    have ea := Nat.div_add_mod a P
    have eb := Nat.div_add_mod b P
    rw [hdecomp, Nat.mul_add, Nat.mul_add, Nat.mul_one] at eb
    have hra := Nat.mod_lt a hP
    have hdelta : P * (d - 1) + J + 1 ≤ b - a := by omega
    have hjd : J * (d - 1) ≤ P * (d - 1) := Nat.mul_le_mul_right _ hJ
    have hsplit : J * d = J * (d - 1) + J := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    change J * d ≤ _
    rw [if_pos (by omega : J + 1 ≤ b - a), hsplit]
    omega

/-- In a monotone sequence avoiding a periodic forbidden block of J residues,
the cumulative rise contributed by jumps of at least J+1 pays J for each
period boundary crossed. This handles jumps crossing several blocks at once. -/
theorem cumulative {P J : ℕ} (hJ : J ≤ P) (hP : 0 < P)
    (a : ℕ → ℕ) (ha : Monotone a) (havoid : ∀ t, J ≤ a t % P) (N : ℕ) :
    J * (a N / P - a 0 / P) ≤
      ∑ t ∈ range N, if J + 1 ≤ a (t+1) - a t then a (t+1) - a t else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have h₀ : a 0 / P ≤ a N / P := Nat.div_le_div_right (ha (Nat.zero_le N))
    have h₁ : a N / P ≤ a (N+1) / P := Nat.div_le_div_right (ha (Nat.le_succ N))
    have hdecomp : a (N+1) / P - a 0 / P =
        (a N / P - a 0 / P) + (a (N+1) / P - a N / P) := by omega
    rw [hdecomp, Nat.mul_add]
    exact Nat.add_le_add ih (oneJump hJ hP (havoid N) (havoid (N+1)) (ha (Nat.le_succ N)))

/-- Simultaneous weighted bound for any finite set of monotone trajectories. -/
theorem family {α : Type*} {P J : ℕ} (hJ : J ≤ P) (hP : 0 < P)
    (S : Finset α) (w : α → ℕ) (a : α → ℕ → ℕ)
    (ha : ∀ q ∈ S, Monotone (a q)) (havoid : ∀ q ∈ S, ∀ t, J ≤ a q t % P)
    (N : ℕ) :
    (∑ q ∈ S, w q * (J * (a q N / P - a q 0 / P))) ≤
      ∑ q ∈ S, w q * (∑ t ∈ range N,
        if J + 1 ≤ a q (t+1) - a q t then a q (t+1) - a q t else 0) := by
  apply sum_le_sum
  intro q hq
  exact Nat.mul_le_mul_left _ (cumulative hJ hP (a q) (ha q hq) (havoid q hq) N)

end PeriodicBarrier
#print axioms PeriodicBarrier.cumulative
#print axioms PeriodicBarrier.family
