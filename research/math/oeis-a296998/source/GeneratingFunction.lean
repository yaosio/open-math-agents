import SignedMain
import Mathlib.RingTheory.PowerSeries.Basic

open PowerSeries Finset GridResult
namespace GridGF
open scoped PowerSeries
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

noncomputable def A : PowerSeries ℤ := PowerSeries.mk (fun n => (a n n : ℤ))
noncomputable def D : PowerSeries ℤ :=
  (1-X)^9*(1+X)^4*(1+X^2)^2*(1+X+X^2)^2

noncomputable def N : PowerSeries ℤ :=
  C (1:ℤ) * X^2 + C (87:ℤ) * X^3 + C (1351:ℤ) * X^4 + C (7043:ℤ) * X^5 + C (23072:ℤ) * X^6 + C (52978:ℤ) * X^7 + C (95887:ℤ) * X^8 + C (138345:ℤ) * X^9 + C (166488:ℤ) * X^10 + C (164998:ℤ) * X^11 + C (137795:ℤ) * X^12 + C (94181:ℤ) * X^13 + C (52940:ℤ) * X^14 + C (23010:ℤ) * X^15 + C (7601:ℤ) * X^16 + C (1647:ℤ) * X^17 + C (251:ℤ) * X^18 + C (15:ℤ) * X^19 + C (-10:ℤ) * X^20

theorem a_zero : a 0 0 = 0 := by
  have h := rectangle_count 0 0
  norm_num [GridTriples.T,Nat.choose] at h
  exact h

theorem a_formula (n : ℕ) : (a n n : ℤ) = GridCount.scaled n / 24 := by
  by_cases h : n = 0
  · subst n
    norm_num [a_zero,GridCount.scaled]
  · have hq := square_scaled n (by omega)
    omega

attribute [local irreducible] GridResult.a

private theorem a_0 : (a 0 0 : ℤ) = 0 := by
  rw [a_formula]
  decide +kernel

private theorem a_1 : (a 1 1 : ℤ) = 0 := by
  rw [a_formula]
  decide +kernel

private theorem a_2 : (a 2 2 : ℤ) = 1 := by
  rw [a_formula]
  decide +kernel

private theorem a_3 : (a 3 3 : ℤ) = 90 := by
  rw [a_formula]
  decide +kernel

private theorem a_4 : (a 4 4 : ℤ) = 1620 := by
  rw [a_formula]
  decide +kernel

private theorem a_5 : (a 5 5 : ℤ) = 11810 := by
  rw [a_formula]
  decide +kernel

private theorem a_6 : (a 6 6 : ℤ) = 56613 := by
  rw [a_formula]
  decide +kernel

private theorem a_7 : (a 7 7 : ℤ) = 206234 := by
  rw [a_formula]
  decide +kernel

private theorem a_8 : (a 8 8 : ℤ) = 623904 := by
  rw [a_formula]
  decide +kernel

private theorem a_9 : (a 9 9 : ℤ) = 1641654 := by
  rw [a_formula]
  decide +kernel

private theorem a_10 : (a 10 10 : ℤ) = 3882985 := by
  rw [a_formula]
  decide +kernel

private theorem a_11 : (a 11 11 : ℤ) = 8431280 := by
  rw [a_formula]
  decide +kernel

private theorem a_12 : (a 12 12 : ℤ) = 17078364 := by
  rw [a_formula]
  decide +kernel

private theorem a_13 : (a 13 13 : ℤ) = 32641102 := by
  rw [a_formula]
  decide +kernel

private theorem a_14 : (a 14 14 : ℤ) = 59401153 := by
  rw [a_formula]
  decide +kernel

private theorem a_15 : (a 15 15 : ℤ) = 103638420 := by
  rw [a_formula]
  decide +kernel

private theorem a_16 : (a 16 16 : ℤ) = 174341920 := by
  rw [a_formula]
  decide +kernel

private theorem a_17 : (a 17 17 : ℤ) = 284041304 := by
  rw [a_formula]
  decide +kernel

private theorem a_18 : (a 18 18 : ℤ) = 449881893 := by
  rw [a_formula]
  decide +kernel

private theorem a_19 : (a 19 19 : ℤ) = 694849380 := by
  rw [a_formula]
  decide +kernel

private theorem a_20 : (a 20 20 : ℤ) = 1049316180 := by
  rw [a_formula]
  decide +kernel

private theorem a_21 : (a 21 21 : ℤ) = 1552766796 := by
  rw [a_formula]
  decide +kernel


theorem expanded (F : PowerSeries ℤ) : D*F =
  C (1:ℤ) * (X^0*F) + C (-3:ℤ) * (X^1*F) + C (1:ℤ) * (X^2*F) + C (3:ℤ) * (X^3*F) + C (-1:ℤ) * (X^4*F) + C (3:ℤ) * (X^5*F) + C (-8:ℤ) * (X^6*F) + C (2:ℤ) * (X^8*F) + C (2:ℤ) * (X^9*F) + C (10:ℤ) * (X^10*F) + C (-10:ℤ) * (X^11*F) + C (-2:ℤ) * (X^12*F) + C (-2:ℤ) * (X^13*F) + C (8:ℤ) * (X^15*F) + C (-3:ℤ) * (X^16*F) + C (1:ℤ) * (X^17*F) + C (-3:ℤ) * (X^18*F) + C (-1:ℤ) * (X^19*F) + C (3:ℤ) * (X^20*F) + C (-1:ℤ) * (X^21*F) := by
  simp [D]
  ring

theorem coeff_A (n : ℕ) : coeff n A = (a n n : ℤ) := by
  simp [A]

def conv (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  (1:ℤ) * (if 0 ≤ n then f (n-0) else 0) + (-3:ℤ) * (if 1 ≤ n then f (n-1) else 0) + (1:ℤ) * (if 2 ≤ n then f (n-2) else 0) + (3:ℤ) * (if 3 ≤ n then f (n-3) else 0) + (-1:ℤ) * (if 4 ≤ n then f (n-4) else 0) + (3:ℤ) * (if 5 ≤ n then f (n-5) else 0) + (-8:ℤ) * (if 6 ≤ n then f (n-6) else 0) + (2:ℤ) * (if 8 ≤ n then f (n-8) else 0) + (2:ℤ) * (if 9 ≤ n then f (n-9) else 0) + (10:ℤ) * (if 10 ≤ n then f (n-10) else 0) + (-10:ℤ) * (if 11 ≤ n then f (n-11) else 0) + (-2:ℤ) * (if 12 ≤ n then f (n-12) else 0) + (-2:ℤ) * (if 13 ≤ n then f (n-13) else 0) + (8:ℤ) * (if 15 ≤ n then f (n-15) else 0) + (-3:ℤ) * (if 16 ≤ n then f (n-16) else 0) + (1:ℤ) * (if 17 ≤ n then f (n-17) else 0) + (-3:ℤ) * (if 18 ≤ n then f (n-18) else 0) + (-1:ℤ) * (if 19 ≤ n then f (n-19) else 0) + (3:ℤ) * (if 20 ≤ n then f (n-20) else 0) + (-1:ℤ) * (if 21 ≤ n then f (n-21) else 0)

theorem conv_large (f : ℕ → ℤ) (n : ℕ) (hn : 21 < n)
    (hr : GridCount.recurrence f (n-21) = 0) : conv f n = 0 := by
  have eq := recurrence_backward f n hn hr
  unfold conv
  simp only [if_pos (Nat.le_trans (by decide : 0 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 1 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 2 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 3 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 4 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 5 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 6 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 8 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 9 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 10 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 11 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 12 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 13 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 15 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 16 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 17 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 18 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 19 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 20 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 21 ≤ 21) (Nat.le_of_lt hn)),Nat.sub_zero]
  linear_combination eq

theorem coeff_expanded (n : ℕ) :
    coeff n (D*A) =
    conv (fun n => (a n n : ℤ)) n := by
  rw [expanded]
  simp only [map_add,coeff_C_mul,coeff_X_pow_mul',coeff_A,conv]

theorem generating_function : D*A = N := by
  ext n
  rw [coeff_expanded]
  unfold N
  simp only [map_add,coeff_C_mul_X_pow]
  by_cases h : n ≤ 21
  · unfold conv
    interval_cases n <;>
      simp only [Nat.reduceSub, if_true, if_false,
        a_0, a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10, a_11, a_12, a_13, a_14, a_15, a_16, a_17, a_18, a_19, a_20, a_21] <;> norm_num
  · have hzero := conv_large (fun n => (a n n : ℤ)) n (by omega)
      (correct_recurrence (n-21) (by omega))
    rw [hzero]
    simp only [if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 2 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 3 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 4 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 5 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 6 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 7 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 8 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 9 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 10 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 11 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 12 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 13 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 14 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 15 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 16 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 17 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 18 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 19 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 20 ≤ 21) (Nat.lt_of_not_ge h)))]
    norm_num

#print axioms generating_function
end GridGF
