import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Sqrt

namespace Mathoverflow75792
inductive Reachable : ℕ → ℕ → Prop
  | one : Reachable 1 1
  | add {m n a b} : Reachable m a → Reachable n b → Reachable (m + n) (a + b)
  | mul {m n a b} : Reachable m a → Reachable n b → Reachable (m * n) (a + b)

theorem Reachable.self (n : ℕ) (hn : 0 < n) : Reachable n n :=
  Nat.le_induction .one (fun _ _ ih ↦ .add ih .one) n hn

theorem not_reachable_zero_fst (n : ℕ) : ¬ Reachable 0 n := by
  intro h; generalize hm : 0 = m at h; induction h with
  | one => exact absurd hm (by decide)
  | add h₁ h₂ => rw [eq_comm, add_eq_zero] at hm; aesop
  | mul h₁ h₂ => rw [eq_comm, mul_eq_zero] at hm; aesop

theorem not_reachable_zero_snd (m : ℕ) : ¬ Reachable m 0 := by
  intro h; generalize hn : 0 = n at h; induction h with
  | one => exact absurd hn (by decide)
  | add h₁ h₂ => rw [eq_comm, add_eq_zero] at hn; aesop
  | mul h₁ h₂ => rw [eq_comm, add_eq_zero] at hn; aesop

theorem Reachable.dec {m n : ℕ} (h : Reachable m n) :
    ∃ m' n', m' + 1 = m ∧ n' + 1 = n := by
  obtain _ | m := m
  · exact absurd h (not_reachable_zero_fst _)
  obtain _ | n := n
  · exact absurd h (not_reachable_zero_snd _)
  exact ⟨_, _, rfl, rfl⟩

theorem Reachable.le {m n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (hm : Reachable m n₁) : Reachable m n₂ := by
  induction hn with
  | refl => exact hm
  | step h ih => convert ih.mul .one; simp

theorem reachable_iff_of_two_le (m n : ℕ) (hm : 2 ≤ m) :
    Reachable m n ↔ ∃ m₁, ∃ _ : m₁ < m, ∃ m₂, ∃ _ : m₂ < m, ∃ n₁, ∃ _ : n₁ < n, ∃ n₂, ∃ _ : n₂ < n,
      n₁ + n₂ = n ∧ Reachable m₁ n₁ ∧ Reachable m₂ n₂ ∧ (m₁ + m₂ = m ∨ m₁ * m₂ = m) := by
  refine ⟨fun hmn ↦ ?_, fun ⟨m₁, hm₁, m₂, hm₂, n₁, hn₁, n₂, hn₂, h₁, h₂, h₃, h₄⟩ ↦
    h₁ ▸ h₄.casesOn (· ▸ .add h₂ h₃) (· ▸ .mul h₂ h₃)⟩
  induction hmn with
  | one => exact absurd hm (by decide)
  | @add m₃ m₄ n₃ n₄ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨m₃, n₃, rfl, rfl⟩ := h₁.dec
      obtain ⟨m₄, n₄, rfl, rfl⟩ := h₂.dec
      refine ⟨m₃ + 1, ?_, m₄ + 1, ?_, n₃ + 1, ?_, n₄ + 1, ?_, rfl, h₁, h₂, .inl rfl⟩ <;> omega
  | @mul m₃ m₄ n₃ n₄ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨m₃, n₃, rfl, rfl⟩ := h₁.dec
      obtain ⟨m₄, n₄, rfl, rfl⟩ := h₂.dec
      obtain _ | m₃ := m₃
      · obtain ⟨m₅, hm₅, m₆, hm₆, n₅, hn₅, n₆, hn₆, h₃, h₄, h₅, h₆⟩ := ih₂ (by omega)
        refine ⟨m₅, ?_, m₆, ?_, n₅+n₃+1, ?_, n₆, ?_, by rw [← h₃]; ring, h₄.le ?_, h₅, ?_⟩
        all_goals omega
      obtain _ | m₄ := m₄
      · obtain ⟨m₅, hm₅, m₆, hm₆, n₅, hn₅, n₆, hn₆, h₃, h₄, h₅, h₆⟩ := ih₁ (by omega)
        refine ⟨m₅, ?_, m₆, ?_, n₅, ?_, n₆+n₄+1, ?_, by rw [← h₃]; ring, h₄, h₅.le ?_, ?_⟩
        all_goals omega
      refine ⟨m₃+2, ?_, m₄+2, ?_, _, ?_, _, ?_, rfl, h₁, h₂, .inr rfl⟩
      · refine (Nat.lt_mul_iff_one_lt_right ?_).2 ?_ <;> omega
      · refine (Nat.lt_mul_iff_one_lt_left ?_).2 ?_ <;> omega
      all_goals omega


end Mathoverflow75792
namespace OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1
open Mathoverflow75792
lemma E_mul (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (if a = 0 then 0 else if a = 1 then 1 else if a % 3 = 0 then 3 ^ (a / 3)
      else if a % 3 = 1 then 4 * 3 ^ (a / 3 - 1) else 2 * 3 ^ (a / 3)) *
    (if b = 0 then 0 else if b = 1 then 1 else if b % 3 = 0 then 3 ^ (b / 3)
      else if b % 3 = 1 then 4 * 3 ^ (b / 3 - 1) else 2 * 3 ^ (b / 3)) ≤
    (if a + b = 0 then 0 else if a + b = 1 then 1 else if (a + b) % 3 = 0 then 3 ^ ((a + b) / 3)
      else if (a + b) % 3 = 1 then 4 * 3 ^ ((a + b) / 3 - 1) else 2 * 3 ^ ((a + b) / 3)) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab0 : a + b ≠ 0 := by omega
  have hab1 : a + b ≠ 1 := by omega
  by_cases ha1 : a = 1
  · subst ha1
    simp only [ha0, hb0, hab0, hab1, ↓reduceIte, one_mul]
    by_cases hb1 : b = 1
    · subst hb1; decide
    · simp only [hb1, ↓reduceIte]
      have hmod : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have hq : 1 ≤ b / 3 := by omega
        have h1' : (1 + b) % 3 = 1 := by omega
        have hd : (1 + b) / 3 = b / 3 := by omega
        simp only [h0, h1', hd]; norm_num
        have hp : 3 ^ (b / 3) = 3 * 3 ^ (b / 3 - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      · have hq : 1 ≤ b / 3 := by omega
        have h2' : (1 + b) % 3 = 2 := by omega
        have hd : (1 + b) / 3 = b / 3 := by omega
        simp only [h1, h2', hd]; norm_num
        have hp : 3 ^ (b / 3) = 3 * 3 ^ (b / 3 - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      · have h0' : (1 + b) % 3 = 0 := by omega
        have hd : (1 + b) / 3 = b / 3 + 1 := by omega
        simp only [h2, h0', hd]; norm_num
        rw [pow_succ']
        omega
  · by_cases hb1 : b = 1
    · subst hb1
      simp only [ha0, ha1, hb0, hab0, hab1, ↓reduceIte, mul_one]
      have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have hq : 1 ≤ a / 3 := by omega
        have h1' : (a + 1) % 3 = 1 := by omega
        have hd : (a + 1) / 3 = a / 3 := by omega
        simp only [h0, h1', hd]; norm_num
        have hp : 3 ^ (a / 3) = 3 * 3 ^ (a / 3 - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      · have hq : 1 ≤ a / 3 := by omega
        have h2' : (a + 1) % 3 = 2 := by omega
        have hd : (a + 1) / 3 = a / 3 := by omega
        simp only [h1, h2', hd]; norm_num
        have hp : 3 ^ (a / 3) = 3 * 3 ^ (a / 3 - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      · have h0' : (a + 1) % 3 = 0 := by omega
        have hd : (a + 1) / 3 = a / 3 + 1 := by omega
        simp only [h2, h0', hd]; norm_num
        rw [pow_succ']
        omega
    · simp only [ha0, ha1, hb0, hb1, hab0, hab1, ↓reduceIte]
      have hma : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hmb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hma with ha_m | ha_m | ha_m <;> rcases hmb with hb_m | hb_m | hb_m
      · have hm : (a + b) % 3 = 0 := by omega
        have hd : (a + b) / 3 = a / 3 + b / 3 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num; rw [pow_add]
      · have hqb : 1 ≤ b / 3 := by omega
        have hm : (a + b) % 3 = 1 := by omega
        have hd : (a + b) / 3 - 1 = a / 3 + (b / 3 - 1) := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add]; ring_nf; exact le_refl _
      · have hm : (a + b) % 3 = 2 := by omega
        have hd : (a + b) / 3 = a / 3 + b / 3 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add]; ring_nf; exact le_refl _
      · have hqa : 1 ≤ a / 3 := by omega
        have hm : (a + b) % 3 = 1 := by omega
        have hd : (a + b) / 3 - 1 = (a / 3 - 1) + b / 3 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add]; ring_nf; exact le_refl _
      · have hqa : 1 ≤ a / 3 := by omega
        have hqb : 1 ≤ b / 3 := by omega
        have hm : (a + b) % 3 = 2 := by omega
        have hd : (a + b) / 3 = (a / 3 - 1) + (b / 3 - 1) + 2 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add, pow_add]
        have h16 : 16 ≤ 2 * 3 ^ 2 := by norm_num
        calc 4 * 3 ^ (a / 3 - 1) * (4 * 3 ^ (b / 3 - 1))
            = 16 * (3 ^ (a / 3 - 1) * 3 ^ (b / 3 - 1)) := by ring
          _ ≤ 2 * 3 ^ 2 * (3 ^ (a / 3 - 1) * 3 ^ (b / 3 - 1)) :=
              Nat.mul_le_mul_right _ h16
          _ = 2 * (3 ^ (a / 3 - 1) * 3 ^ (b / 3 - 1) * 3 ^ 2) := by ring
      · have hqa : 1 ≤ a / 3 := by omega
        have hm : (a + b) % 3 = 0 := by omega
        have hd : (a + b) / 3 = (a / 3 - 1) + b / 3 + 2 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add, pow_add]
        have h8 : 8 ≤ 3 ^ 2 := by norm_num
        calc 4 * 3 ^ (a / 3 - 1) * (2 * 3 ^ (b / 3))
            = 8 * (3 ^ (a / 3 - 1) * 3 ^ (b / 3)) := by ring
          _ ≤ 3 ^ 2 * (3 ^ (a / 3 - 1) * 3 ^ (b / 3)) :=
              Nat.mul_le_mul_right _ h8
          _ = 3 ^ (a / 3 - 1) * 3 ^ (b / 3) * 3 ^ 2 := by ring
      · have hm : (a + b) % 3 = 2 := by omega
        have hd : (a + b) / 3 = a / 3 + b / 3 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add]; ring_nf; exact le_refl _
      · have hqb : 1 ≤ b / 3 := by omega
        have hm : (a + b) % 3 = 0 := by omega
        have hd : (a + b) / 3 = a / 3 + (b / 3 - 1) + 2 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add, pow_add]
        have h8 : 8 ≤ 3 ^ 2 := by norm_num
        calc 2 * 3 ^ (a / 3) * (4 * 3 ^ (b / 3 - 1))
            = 8 * (3 ^ (a / 3) * 3 ^ (b / 3 - 1)) := by ring
          _ ≤ 3 ^ 2 * (3 ^ (a / 3) * 3 ^ (b / 3 - 1)) :=
              Nat.mul_le_mul_right _ h8
          _ = 3 ^ (a / 3) * 3 ^ (b / 3 - 1) * 3 ^ 2 := by ring
      · have hm : (a + b) % 3 = 1 := by omega
        have hd : (a + b) / 3 - 1 = a / 3 + b / 3 := by omega
        simp only [ha_m, hb_m, hm, hd]; norm_num
        rw [pow_add]; ring_nf; exact le_refl _

lemma E_add (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (if a = 0 then 0 else if a = 1 then 1 else if a % 3 = 0 then 3 ^ (a / 3)
      else if a % 3 = 1 then 4 * 3 ^ (a / 3 - 1) else 2 * 3 ^ (a / 3)) +
    (if b = 0 then 0 else if b = 1 then 1 else if b % 3 = 0 then 3 ^ (b / 3)
      else if b % 3 = 1 then 4 * 3 ^ (b / 3 - 1) else 2 * 3 ^ (b / 3)) ≤
    (if a + b = 0 then 0 else if a + b = 1 then 1 else if (a + b) % 3 = 0 then 3 ^ ((a + b) / 3)
      else if (a + b) % 3 = 1 then 4 * 3 ^ ((a + b) / 3 - 1) else 2 * 3 ^ ((a + b) / 3)) := by
  have hge2 : ∀ t : ℕ, 2 ≤ t →
      2 ≤ (if t = 0 then 0 else if t = 1 then 1 else if t % 3 = 0 then 3 ^ (t / 3)
        else if t % 3 = 1 then 4 * 3 ^ (t / 3 - 1) else 2 * 3 ^ (t / 3)) := by
    intro t ht
    have ht0 : t ≠ 0 := by omega
    have ht1 : t ≠ 1 := by omega
    simp only [ht0, ht1, ↓reduceIte]
    split_ifs with h0 h1
    · have hq : 1 ≤ t / 3 := by omega
      have h3 : 3 ^ 1 ≤ 3 ^ (t / 3) := Nat.pow_le_pow_right (by decide) hq
      omega
    · have hp : 1 ≤ 3 ^ (t / 3 - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    · have hp : 1 ≤ 3 ^ (t / 3) := Nat.one_le_pow _ _ (by decide)
      omega
  have hone : ∀ t : ℕ, 1 ≤ t →
      1 + (if t = 0 then 0 else if t = 1 then 1 else if t % 3 = 0 then 3 ^ (t / 3)
        else if t % 3 = 1 then 4 * 3 ^ (t / 3 - 1) else 2 * 3 ^ (t / 3)) ≤
      (if t + 1 = 0 then 0 else if t + 1 = 1 then 1 else if (t + 1) % 3 = 0 then 3 ^ ((t + 1) / 3)
        else if (t + 1) % 3 = 1 then 4 * 3 ^ ((t + 1) / 3 - 1) else 2 * 3 ^ ((t + 1) / 3)) := by
    intro t ht
    by_cases ht1 : t = 1
    · subst ht1; decide
    · have ht0 : t ≠ 0 := by omega
      have hs0 : t + 1 ≠ 0 := by omega
      have hs1 : t + 1 ≠ 1 := by omega
      simp only [ht0, ht1, hs0, hs1, ↓reduceIte]
      have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hm with h0 | h1 | h2
      · have hq : 1 ≤ t / 3 := by omega
        have hm' : (t + 1) % 3 = 1 := by omega
        have hd : (t + 1) / 3 = t / 3 := by omega
        simp only [h0, hm', hd]; norm_num
        have hp : 3 ^ (t / 3) = 3 * 3 ^ (t / 3 - 1) := by
          rw [← pow_succ']; congr 1; omega
        have hp1 : 1 ≤ 3 ^ (t / 3 - 1) := Nat.one_le_pow _ _ (by decide)
        omega
      · have hq : 1 ≤ t / 3 := by omega
        have hm' : (t + 1) % 3 = 2 := by omega
        have hd : (t + 1) / 3 = t / 3 := by omega
        simp only [h1, hm', hd]; norm_num
        have hp : 3 ^ (t / 3) = 3 * 3 ^ (t / 3 - 1) := by
          rw [← pow_succ']; congr 1; omega
        have hp1 : 1 ≤ 3 ^ (t / 3 - 1) := Nat.one_le_pow _ _ (by decide)
        omega
      · have hm' : (t + 1) % 3 = 0 := by omega
        have hd : (t + 1) / 3 = t / 3 + 1 := by omega
        simp only [h2, hm', hd]; norm_num
        rw [pow_succ']
        have hp1 : 1 ≤ 3 ^ (t / 3) := Nat.one_le_pow _ _ (by decide)
        omega
  by_cases ha1 : a = 1
  · subst ha1
    simpa [Nat.add_comm] using hone b hb
  · by_cases hb1 : b = 1
    · subst hb1
      simpa [Nat.add_comm] using hone a ha
    · have hA := hge2 a (by omega)
      have hB := hge2 b (by omega)
      have hmul := E_mul a b ha hb
      nlinarith

lemma reachable_pos_snd {m k : ℕ} (h : Reachable m k) : 1 ≤ k := by
  induction h with
  | one => decide
  | add _ _ ih1 ih2 => omega
  | mul _ _ ih1 ih2 => omega

lemma reachable_le_E {m k : ℕ} (h : Reachable m k) :
    m ≤ (if k = 0 then 0 else if k = 1 then 1 else if k % 3 = 0 then 3 ^ (k / 3)
      else if k % 3 = 1 then 4 * 3 ^ (k / 3 - 1) else 2 * 3 ^ (k / 3)) := by
  induction h with
  | one => decide
  | add h1 h2 ih1 ih2 =>
    exact le_trans (Nat.add_le_add ih1 ih2) (E_add _ _ (reachable_pos_snd h1) (reachable_pos_snd h2))
  | mul h1 h2 ih1 ih2 =>
    exact le_trans (Nat.mul_le_mul ih1 ih2) (E_mul _ _ (reachable_pos_snd h1) (reachable_pos_snd h2))


end OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1
namespace OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1
open Mathoverflow75792
def H1 : Prop := ∀ n : ℕ, 45 ≤ n → n ≤ 126 → n = 45 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k
def H2 : Prop := ∀ n : ℕ, 45 ≤ n → n ≤ 126 → n ≠ 45 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k
end OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1


-- Reduction Mathoverflow75792.complexity_two_pow.R2.H1.R1.H2.R1.H2.R1.H2.R1 of step Mathoverflow75792.complexity_two_pow.R2.H1.R1.H2.R1.H2.R1.H2
-- Credit: @yaosio
-- Split by exponent ranges to enable separately certificate-checked proofs.

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1_H2_R1

open Mathoverflow75792

def H1 : Prop := ∀ n : ℕ, 46 ≤ n → n ≤ 59 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k
def H2 : Prop := ∀ n : ℕ, 60 ≤ n → n ≤ 65 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k
def H3 : Prop := ∀ n : ℕ, 66 ≤ n → n ≤ 80 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k
def H4 : Prop := ∀ n : ℕ, 81 ≤ n → n ≤ 126 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn htop hne k hk
  by_cases h : n ≤ 59
  · exact h1 n (by omega) h k hk
  by_cases h' : n ≤ 65
  · exact h2 n (by omega) h' k hk
  by_cases h'' : n ≤ 80
  · exact h3 n (by omega) h'' k hk
  · exact h4 n (by omega) htop k hk

end OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1_H2_R1

#print axioms OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1_H2_R1.main
