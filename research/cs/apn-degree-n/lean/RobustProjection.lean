import WalshProjection

open scoped BigOperators
open APNWalshProjection

namespace APNRobustProjection

lemma chi_symm {n : ℕ} (a b : V n) : χ a b = χ b a := by
  simp only [χ,dot,mul_comm]

/-- Parseval for the unnormalized integer Walsh transform. -/
theorem parseval {n : ℕ} (f : V n → ℤ) :
    (∑ a : V n, transform f a ^ 2) = (Fintype.card (V n) : ℤ) * ∑ b, f b ^ 2 := by
  classical
  calc
    (∑ a : V n, transform f a ^ 2) =
        ∑ a : V n, ∑ b : V n, f b * (transform f a * χ a b) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [pow_two]
      calc
        transform f a * transform f a =
            transform f a * ∑ b : V n, f b * χ a b := by rfl
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ = ∑ b : V n, f b * ∑ a : V n, transform f a * χ a b := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = (Fintype.card (V n) : ℤ) * ∑ b, f b ^ 2 := by
      simp_rw [inversion]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring

def sgn (w : ℤ) : ℤ := if w < 0 then -1 else 1

lemma sign_cases (w : ℤ) : sgn w = 1 ∨ sgn w = -1 := by
  unfold sgn
  split <;> simp

lemma chi_cases {n : ℕ} (a b : V n) : χ a b = 1 ∨ χ a b = -1 := by
  unfold χ sign
  split <;> simp

/-- Any nonzero coefficient left after subtracting an odd signed sum of Q's
from a multiple of 2Q has squared magnitude at least Q². -/
theorem odd_defect (Q T k : ℤ) (hQ : 0 < Q) (hT : 2 ∣ T-1) :
    Q^2 ≤ (2*Q*k - Q*T)^2 := by
  obtain ⟨j,hj⟩ := hT
  have hn : 2*k-T ≠ 0 := by omega
  have hb : 1 ≤ (2*k-T)^2 := by
    rcases lt_or_gt_of_ne hn with h|h
    · have hh : 2*k-T ≤ -1 := by omega
      nlinarith
    · have hh : 1 ≤ 2*k-T := by omega
      nlinarith
  calc
    Q^2 = Q^2 * 1 := by ring
    _ ≤ Q^2 * (2*k-T)^2 := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = (2*Q*k - Q*T)^2 := by ring

/-- Row-level quantitative obstruction. W0 and every Walsh coefficient of W
are divisible by 2Q; the number of nonzero index vectors is odd. -/
theorem signed_row_defect {n : ℕ} (W : V n → ℤ) (Q : ℤ)
    (hQ : 0 < Q) (hM : Even (Fintype.card (V n)))
    (h0 : 2*Q ∣ W 0) (hW : ∀ y, 2*Q ∣ transform W y) :
    Q^2 ≤ ∑ b : V n, if b=0 then 0 else (W b-Q*sgn (W b))^2 := by
  classical
  let δ : V n → ℤ := fun b => if b=0 then 0 else W b-Q*sgn (W b)
  have hδ : ∀ y, Q^2 ≤ transform δ y ^ 2 := by
    intro y
    let C : Finset (V n) := Finset.univ.erase 0
    let T : ℤ := ∑ b ∈ C, sgn (W b)*χ y b
    have hC : (C.card : ℤ) = (Fintype.card (V n) : ℤ)-1 := by
      have hcard : C.card = Fintype.card (V n)-1 := by simp [C]
      rw [hcard, Nat.cast_sub (by exact Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero), Nat.cast_one]
    have hodd : 2 ∣ T-1 := by
      have hd : 2 ∣ ∑ b ∈ C, (sgn (W b)*χ y b-1) := by
        apply Finset.dvd_sum
        intro b _
        rcases sign_cases (W b) with h|h <;> rcases chi_cases y b with h'|h' <;> simp [h,h']
      rw [Finset.sum_sub_distrib,Finset.sum_const, nsmul_eq_mul, mul_one,hC] at hd
      obtain ⟨m,hm⟩ := hM
      have hc : (Fintype.card (V n) : ℤ) = 2 * (m : ℤ) := by exact_mod_cast (by omega : Fintype.card (V n)=2*m)
      obtain ⟨j,hj⟩ := hd
      exact ⟨j+m-1, by omega⟩
    have hsum : transform δ y = transform W y - W 0 - Q*T := by
      have hsplit : (∑ b : V n, W b * χ y b) =
          (∑ b ∈ C, W b * χ y b) + W 0 := by
        have := Finset.sum_erase_add (Finset.univ : Finset (V n)) (f := fun b => W b * χ y b) (Finset.mem_univ 0)
        simpa [C, χ,dot,sign] using this.symm
      have hd : transform δ y = ∑ b ∈ C, δ b * χ y b := by
        have hh := Finset.sum_erase_add (Finset.univ : Finset (V n)) (f := fun b => δ b * χ y b) (Finset.mem_univ 0)
        simpa [transform,C,δ] using hh.symm
      rw [hd]
      have hsum' : (∑ b ∈ C, δ b * χ y b) =
          (∑ b ∈ C, W b * χ y b) - Q*T := by
        unfold T
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro b hb
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
        simp [δ,hb0]
        ring
      rw [hsum', transform, hsplit]
      ring
    obtain ⟨k,hk⟩ := hW y
    obtain ⟨l,hl⟩ := h0
    rw [hsum,hk,hl]
    convert odd_defect Q T (k-l) hQ hodd using 1 <;> ring
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => hδ y)
  rw [Finset.sum_const, nsmul_eq_mul, parseval] at h
  have hc : 0 < (Fintype.card (V n) : ℤ) := by exact_mod_cast Fintype.card_pos
  have hh := le_of_mul_le_mul_left h hc
  simpa [δ] using hh

/-- A row's excess squared Walsh amplitude is at least Q⁴. -/
theorem row_fourth_defect {n : ℕ} (W : V n → ℤ) (Q : ℤ)
    (hQ : 0 < Q) (hM : Even (Fintype.card (V n)))
    (h0 : 2*Q ∣ W 0) (hW : ∀ y, 2*Q ∣ transform W y) :
    Q^4 ≤ ∑ b : V n, if b=0 then 0 else (W b^2-Q^2)^2 := by
  classical
  have h := signed_row_defect W Q hQ hM h0 hW
  calc
    Q^4 = Q^2 * Q^2 := by ring
    _ ≤ Q^2 * (∑ b : V n, if b=0 then 0 else (W b-Q*sgn (W b))^2) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : b=0
      · simp [hb]
      · simp only [hb,if_false]
        by_cases hw : W b < 0
        · rw [sgn,if_pos hw]
          have hsq : Q^2 ≤ (W b-Q)^2 := by nlinarith
          calc
            Q^2*(W b-Q*(-1))^2 ≤ (W b-Q)^2*(W b-Q*(-1))^2 :=
              mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            _ = (W b^2-Q^2)^2 := by ring
        · rw [sgn,if_neg hw]
          have hsq : Q^2 ≤ (W b+Q)^2 := by nlinarith
          calc
            Q^2*(W b-Q*1)^2 ≤ (W b+Q)^2*(W b-Q*1)^2 :=
              mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            _ = (W b^2-Q^2)^2 := by ring

#print axioms parseval
#print axioms signed_row_defect
#print axioms row_fourth_defect
end APNRobustProjection
