import Mathlib.Tactic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factors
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
end OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1

-- Credit: @yaosio; checker framework adapted with attribution from @pankajarm
-- proof of n=20..44, building on @zxcipo753 / PR #282398.
-- New generalized certificate for exponents 60..65.

/-!
The Selfridge bound is discretely convex. For a number of complexity at most 129,
removing each factor of three saves three units in the bound for its cofactor.
-/

namespace PackedBounds

/-- One guard bit per fixed-width natural digit. -/
def pack (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^(w+1) * pack w xs + x

def guards (w n : ℕ) : ℕ := pack w (List.replicate n (2^w))

def checkLe (w : ℕ) (xs ys : List ℕ) : Bool :=
  let g := guards w xs.length
  ((g + pack w ys - pack w xs) &&& g) == g

lemma guards_succ (w n : ℕ) : guards w (n+1) = 2^(w+1)*guards w n + 2^w := by
  simp [guards, List.replicate_succ, pack]

lemma pack_le_guards (w : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < 2^w) : pack w xs ≤ guards w xs.length := by
  induction xs with
  | nil => simp [pack,guards]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [List.length_cons, guards_succ]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ht) (Nat.le_of_lt hx)

/-- AND separates cleanly at a power-of-two digit boundary. -/
lemma and_concat {i a b x y : ℕ} (ha : a < 2^i) (hb : b < 2^i) :
    (2^i*x+a) &&& (2^i*y+b) = 2^i*(x &&& y)+(a &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ (lt_of_le_of_lt Nat.and_le_left ha)]
  by_cases h : j < i <;> simp [h, Nat.testBit_and]

/-- A single bitwise natural-number test certifies every component inequality. -/
theorem checkLe_sound (w : ℕ) (xs ys : List ℕ) (hlen : xs.length=ys.length)
    (hx : ∀ x ∈ xs, x < 2^w) (hy : ∀ y ∈ ys, y < 2^w)
    (hc : checkLe w xs ys = true) : List.Forall₂ (· ≤ ·) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Forall₂.nil
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length=ys.length := by simpa using hlen
      have xlt := hx x (by simp)
      have ylt := hy y (by simp)
      have xt : ∀ z ∈ xs, z < 2^w := fun z hz => hx z (by simp [hz])
      have yt : ∀ z ∈ ys, z < 2^w := fun z hz => hy z (by simp [hz])
      let B := 2^w
      let C := 2^(w+1)
      let G := guards w xs.length
      let X := pack w xs
      let Y := pack w ys
      have hB : 0 < B := by dsimp [B]; positivity
      have hC : C = 2*B := by dsimp [B,C]; rw [pow_succ]; ring
      have hX : X ≤ G := pack_le_guards w xs xt
      have hxle : x ≤ B+y := by dsimp [B]; omega
      have htail : X ≤ G+Y := by omega
      have h₁ := Nat.sub_add_cancel hxle
      have h₂ := Nat.sub_add_cancel htail
      have h₃ := congrArg (fun z => C*z) h₂
      simp only [Nat.mul_add] at h₃
      have hZ : guards w (x::xs).length + pack w (y::ys) - pack w (x::xs) =
          C*(G+Y-X)+(B+y-x) := by
        apply Nat.sub_eq_of_eq_add
        rw [List.length_cons, guards_succ, pack, pack]
        change C*G+B + (C*Y+y) = C*(G+Y-X)+(B+y-x)+(C*X+x)
        have h₄ : C*(G+Y) = C*G+C*Y := Nat.mul_add _ _ _
        omega
      have hD : B+y-x < C := by change y < B at ylt; omega
      have hBC : B<C := by omega
      have h' : (C*(G+Y-X)+(B+y-x)) &&& (C*G+B) = C*G+B := by
        unfold checkLe at hc
        simp only [beq_iff_eq] at hc
        rw [hZ, List.length_cons, guards_succ] at hc
        exact hc
      have hstep := and_concat (i:=w+1) (x:=G+Y-X) (y:=G) hD hBC
      change (C*(G+Y-X)+(B+y-x)) &&& (C*G+B) = C*((G+Y-X)&&&G)+((B+y-x)&&&B) at hstep
      rw [hstep] at h'
      have hlow : (B+y-x)&&&B = B := by
        have hmod := congrArg (fun z => z%C) h'
        simp only [Nat.mul_add_mod_self_left] at hmod
        rwa [Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left hD),Nat.mod_eq_of_lt hBC] at hmod
      have htest := congrArg (fun z => z.testBit w) hlow
      have hbit : B.testBit w = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by rfl) hBC
      rw [Nat.testBit_and,hbit,Bool.and_true] at htest
      have hdge : B ≤ B+y-x := Nat.ge_two_pow_of_testBit htest
      have hxy : x ≤ y := by omega
      have hhigh : (G+Y-X)&&&G = G := by
        rw [hlow] at h'
        have hm : C*((G+Y-X)&&&G) = C*G := Nat.add_right_cancel h'
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0<C) hm
      have htailCheck : checkLe w xs ys = true := by
        unfold checkLe
        simp only [beq_iff_eq]
        exact hhigh
      exact List.Forall₂.cons hxy (ih ys hlen' xt yt htailCheck)

lemma pack_mul (w a : ℕ) (xs : List ℕ) : pack w (xs.map (fun x => a*x)) = a*pack w xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => simp [pack,ih]; ring

lemma pack_add_const (w a : ℕ) (xs : List ℕ) :
    pack w (xs.map (fun x => x+a)) = pack w xs + a*pack w (List.replicate xs.length 1) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => simp [pack,ih,List.replicate_succ]; ring

lemma pack_append (w : ℕ) (xs ys : List ℕ) :
    pack w (xs++ys) = 2^((w+1)*xs.length)*pack w ys + pack w xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [List.cons_append,pack,ih,List.length_cons,Nat.mul_succ,pow_add,pack]
    ring

lemma pack_lt (w : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < 2^(w+1)) :
    pack w xs < 2^((w+1)*xs.length) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [pack,List.length_cons]
    calc
      2^(w+1)*pack w xs+x < 2^(w+1)*(pack w xs+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ 2^(w+1)*2^((w+1)*xs.length) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [Nat.mul_succ,pow_add _ ((w+1)*xs.length) (w+1)]; ring

/-- Rotate the packed representation by a whole number of digits, without unpacking it. -/
theorem pack_rotate (w : ℕ) (xs : List ℕ) (r : ℕ) (hr : r ≤ xs.length)
    (h : ∀ x ∈ xs, x < 2^(w+1)) :
    pack w (xs.drop r ++ xs.take r) = pack w xs / 2^((w+1)*r) +
      (pack w xs % 2^((w+1)*r)) * 2^((w+1)*(xs.length-r)) := by
  have ht : (xs.take r).length = r := by simp [List.length_take, min_eq_left hr]
  have hp := pack_append w (xs.take r) (xs.drop r)
  rw [List.take_append_drop,ht] at hp
  have hlo : pack w (xs.take r) < 2^((w+1)*r) := by
    have H := pack_lt w (xs.take r) (fun x hx => h x (List.mem_of_mem_take hx))
    simpa only [ht] using H
  rw [hp, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlo,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hlo,pack_append,List.length_drop]
  ring

def addPos (a x : ℕ) : ℕ := if x=0 then 0 else x+a
def mask (x : ℕ) : ℕ := if x=0 then 0 else 1
lemma pack_add_pos (w a : ℕ) (xs : List ℕ) :
    pack w (xs.map (addPos a)) = pack w xs + a*pack w (xs.map mask) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    by_cases h : x=0 <;> simp [pack,ih,addPos,mask,h] <;> ring

lemma forall₂_get {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (i : ℕ) (hx : i<xs.length) (hy : i<ys.length) : R xs[i] ys[i] := by
  induction h generalizing i with
  | nil => simp at hx
  | @cons x y xs ys hxy hrest ih =>
    cases i with
    | zero => simpa using hxy
    | succ i => exact ih i (by simpa using hx) (by simpa using hy)

lemma rotated_get (xs : List ℕ) (r s : ℕ) (hr : r<xs.length) (hs : s<xs.length) :
    (xs.drop r ++ xs.take r)[s]'(by simp [List.length_drop,List.length_take,min_eq_left (Nat.le_of_lt hr)]; omega)
    = xs[(r+s)%xs.length]'(Nat.mod_lt _ (by omega)) := by
  by_cases h : r+s < xs.length
  · rw [List.getElem_append_left (by simp [List.length_drop]; omega),List.getElem_drop]
    congr 1
    exact (Nat.mod_eq_of_lt h).symm
  · rw [List.getElem_append_right (by simp [List.length_drop]; omega),List.getElem_take]
    congr 1
    rw [List.length_drop,Nat.mod_eq_sub_mod (by omega : xs.length ≤ r+s),Nat.mod_eq_of_lt (by omega : r+s-xs.length < xs.length)]
    omega

def rotPacked (w n p r : ℕ) : ℕ :=
  let q := 2^((w+1)*r)
  p/q + (p%q)*2^((w+1)*(n-r))

def rowMax (xs : List ℕ) := xs.max?.getD 0
def rowMin (xs : List ℕ) := xs.min?.getD 0

lemma le_rowMax {xs : List ℕ} {x : ℕ} (hx : x∈xs) : x ≤ rowMax xs :=
  List.le_max?_getD_of_mem hx
lemma rowMin_le {xs : List ℕ} {x : ℕ} (hx : x∈xs) : rowMin xs ≤ x :=
  List.min?_getD_le_of_mem hx

/-- Check one whole row of cyclic product inequalities by one packed comparison. -/
def mulOne (w a r : ℕ) (xs ys : List ℕ) : Bool :=
  if a*rowMax xs ≤ rowMin ys then true else
    let g := guards w xs.length
    ((g + rotPacked w ys.length (pack w ys) r - a*pack w xs) &&& g) == g

theorem mulOne_sound {w a r : ℕ} {xs ys : List ℕ} (hlen : xs.length=ys.length)
    (hr : r<ys.length) (hx : a*rowMax xs < 2^w) (hy : rowMax ys < 2^w)
    (hc : mulOne w a r xs ys = true) {s : ℕ} (hs : s<xs.length) :
    a*xs[s] ≤ ys[(r+s)%ys.length]'(Nat.mod_lt _ (by omega)) := by
  unfold mulOne at hc
  split at hc
  · rename_i h
    exact (Nat.mul_le_mul_left _ (le_rowMax (List.getElem_mem hs))).trans
      (h.trans (rowMin_le (List.getElem_mem (Nat.mod_lt _ (by omega)))))
  · have hx' : ∀ z ∈ xs.map (fun x => a*x), z < 2^w := by
      intro z hz
      obtain ⟨x,hm,rfl⟩ := List.mem_map.mp hz
      exact (Nat.mul_le_mul_left _ (le_rowMax hm)).trans_lt hx
    have hy' : ∀ z ∈ ys.drop r ++ ys.take r, z < 2^w := by
      intro z hz
      rcases List.mem_append.mp hz with h|h
      · exact (le_rowMax (List.mem_of_mem_drop h)).trans_lt hy
      · exact (le_rowMax (List.mem_of_mem_take h)).trans_lt hy
    have hp := pack_rotate w ys r (Nat.le_of_lt hr) (fun z hz =>
      (le_rowMax hz).trans_lt (hy.trans (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega : w < w+1))))
    have ch : checkLe w (xs.map (fun x => a*x)) (ys.drop r ++ ys.take r) = true := by
      unfold checkLe
      rw [List.length_map,pack_mul,hp]
      exact hc
    have hl : (xs.map (fun x => a*x)).length = (ys.drop r ++ ys.take r).length := by
      simp [List.length_drop,List.length_take,min_eq_left (Nat.le_of_lt hr)]; omega
    have h := forall₂_get (checkLe_sound w _ _ hl hx' hy' ch) s (by simpa using hs) (by rw [←hl]; simpa using hs)
    rw [List.getElem_map,rotated_get ys r s hr (by omega)] at h
    exact h

/-- Like mulOne, skipping zero entries that represent unreachable residues. -/
def addOne (w a r : ℕ) (xs ys : List ℕ) : Bool :=
  if a+rowMax xs ≤ rowMin ys then true else
    let g := guards w xs.length
    ((g + rotPacked w ys.length (pack w ys) r - (pack w xs+a*pack w (xs.map mask))) &&& g) == g

theorem addOne_sound {w a r : ℕ} {xs ys : List ℕ} (hlen : xs.length=ys.length)
    (hr : r<ys.length) (hx : a+rowMax xs < 2^w) (hy : rowMax ys < 2^w)
    (hc : addOne w a r xs ys = true) {s : ℕ} (hs : s<xs.length) (hpos : 0<xs[s]) :
    a+xs[s] ≤ ys[(r+s)%ys.length]'(Nat.mod_lt _ (by omega)) := by
  unfold addOne at hc
  split at hc
  · rename_i h
    exact (Nat.add_le_add_left (le_rowMax (List.getElem_mem hs)) _).trans
      (h.trans (rowMin_le (List.getElem_mem (Nat.mod_lt _ (by omega)))))
  · have hx' : ∀ z ∈ xs.map (addPos a), z < 2^w := by
      intro z hz
      obtain ⟨x,hm,rfl⟩ := List.mem_map.mp hz
      unfold addPos
      split
      · positivity
      · have h := Nat.add_le_add_left (le_rowMax hm) a
        omega
    have hy' : ∀ z ∈ ys.drop r ++ ys.take r, z < 2^w := by
      intro z hz
      rcases List.mem_append.mp hz with h|h
      · exact (le_rowMax (List.mem_of_mem_drop h)).trans_lt hy
      · exact (le_rowMax (List.mem_of_mem_take h)).trans_lt hy
    have hp := pack_rotate w ys r (Nat.le_of_lt hr) (fun z hz =>
      (le_rowMax hz).trans_lt (hy.trans (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega : w < w+1))))
    have ch : checkLe w (xs.map (addPos a)) (ys.drop r ++ ys.take r) = true := by
      unfold checkLe
      rw [List.length_map,pack_add_pos,hp]
      exact hc
    have hl : (xs.map (addPos a)).length = (ys.drop r ++ ys.take r).length := by
      simp [List.length_drop,List.length_take,min_eq_left (Nat.le_of_lt hr)]; omega
    have h := forall₂_get (checkLe_sound w _ _ hl hx' hy' ch) s (by simpa using hs) (by rw [←hl]; simpa using hs)
    rw [List.getElem_map,rotated_get ys r s hr (by omega)] at h
    simp only [addPos,if_neg (by omega : ¬ xs[s]=0)] at h
    omega

def mulCheck (w : ℕ) (A B C : List ℕ) : Bool :=
  decide (A.length=C.length) && decide (B.length=C.length) &&
  decide (rowMax A*rowMax B<2^w) && decide (rowMax C<2^w) &&
  (if rowMax A*rowMax B≤rowMin C then true else
    (List.range C.length).all fun r => mulOne w (A[r]?.getD 0) r B C)

theorem mulCheck_sound {w : ℕ} {A B C : List ℕ} (hc : mulCheck w A B C = true)
    {r s : ℕ} (hr : r<A.length) (hs : s<B.length) (hC : 0<C.length) :
    A[r]*B[s]≤C[(r+s)%C.length]'(Nat.mod_lt _ hC) := by
  simp only [mulCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨ha,hb⟩,hp⟩,hy⟩,h⟩ := hc
  split at h
  · rename_i hmax
    exact (Nat.mul_le_mul (le_rowMax (List.getElem_mem hr)) (le_rowMax (List.getElem_mem hs))).trans
      (hmax.trans (rowMin_le (List.getElem_mem (Nat.mod_lt _ hC))))
  · have hrow := List.all_eq_true.mp h r (List.mem_range.mpr (by omega))
    rw [List.getElem?_eq_getElem hr] at hrow
    simp only [Option.getD_some] at hrow
    exact mulOne_sound hb (by omega) ((Nat.mul_le_mul_right _ (le_rowMax (List.getElem_mem hr))).trans_lt hp) hy hrow hs

def addCheck (w : ℕ) (A B C : List ℕ) : Bool :=
  decide (A.length=C.length) && decide (B.length=C.length) &&
  decide (rowMax A+rowMax B<2^w) && decide (rowMax C<2^w) &&
  (if rowMax A+rowMax B≤rowMin C then true else
    (List.range C.length).all fun r =>
      let a:=A[r]?.getD 0
      if a=0 then true else addOne w a r B C)

theorem addCheck_sound {w : ℕ} {A B C : List ℕ} (hc : addCheck w A B C = true)
    {r s : ℕ} (hr : r<A.length) (hs : s<B.length) (hC : 0<C.length)
    (hrp : 0<A[r]) (hsp : 0<B[s]) : A[r]+B[s]≤C[(r+s)%C.length]'(Nat.mod_lt _ hC) := by
  simp only [addCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨ha,hb⟩,hp⟩,hy⟩,h⟩ := hc
  split at h
  · rename_i hmax
    exact (Nat.add_le_add (le_rowMax (List.getElem_mem hr)) (le_rowMax (List.getElem_mem hs))).trans
      (hmax.trans (rowMin_le (List.getElem_mem (Nat.mod_lt _ hC))))
  · have hrow := List.all_eq_true.mp h r (List.mem_range.mpr (by omega))
    rw [List.getElem?_eq_getElem hr] at hrow
    simp only [Option.getD_some,if_neg (by omega : ¬ A[r]=0)] at hrow
    exact addOne_sound hb (by omega) ((Nat.add_le_add_right (le_rowMax (List.getElem_mem hr)) _).trans_lt hp) hy hrow hs hsp

end PackedBounds
namespace PackedVec
open PackedBounds

lemma pack_get (w : ℕ) (xs : List ℕ) (h : ∀ x∈xs, x < 2^(w+1)) (i : ℕ) (hi : i<xs.length) :
    (pack w xs / 2^((w+1)*i))%2^(w+1)=xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y∈xs, y < 2^(w+1) := fun y hy => h y (by simp [hy])
    cases i with
    | zero => simp [pack,Nat.mod_eq_of_lt hx]
    | succ i =>
      rw [Nat.mul_succ,pow_add,Nat.mul_comm (2^((w+1)*i)),←Nat.div_div_eq_div_mul,pack,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hx,add_zero]
      exact ih ht i (by simpa using hi)

structure Vec (w : ℕ) where
  vals : List ℕ
  p : ℕ
  maskP : ℕ
  mx : ℕ
  mn : ℕ
  len : ℕ
  hp : p=pack w vals
  hm : maskP=pack w (vals.map mask)
  hx : mx=rowMax vals
  hn : mn=rowMin vals
  hl : len=vals.length

def make (w : ℕ) (xs : List ℕ) : Vec w := ⟨xs,pack w xs,pack w (xs.map mask),rowMax xs,rowMin xs,xs.length,rfl,rfl,rfl,rfl,rfl⟩

def digit {w : ℕ} (v : Vec w) (i : ℕ) : ℕ := (v.p >>> ((w+1)*i))%2^(w+1)

lemma digit_eq {w : ℕ} (v : Vec w) (h : v.mx<2^w) (i : ℕ) (hi : i<v.len) :
    digit v i=v.vals[i]'(by rw [←v.hl]; exact hi) := by
  unfold digit
  rw [v.hp,Nat.shiftRight_eq_div_pow]
  exact pack_get w v.vals (fun x hx => (le_rowMax hx).trans_lt ((v.hx ▸ h).trans (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by omega : w<w+1)))) i (by rw [←v.hl]; exact hi)

def mulOne {w : ℕ} (a r : ℕ) (B C : Vec w) : Bool :=
  if a*B.mx≤C.mn then true else
    let g:=guards w B.len
    ((g+rotPacked w C.len C.p r-a*B.p)&&&g)==g

def addOne {w : ℕ} (a r : ℕ) (B C : Vec w) : Bool :=
  if a+B.mx≤C.mn then true else
    let g:=guards w B.len
    ((g+rotPacked w C.len C.p r-(B.p+a*B.maskP))&&&g)==g

lemma mulOne_eq {w : ℕ} (a r : ℕ) (B C : Vec w) : mulOne a r B C=PackedBounds.mulOne w a r B.vals C.vals := by
  unfold mulOne PackedBounds.mulOne
  rw [B.hx,C.hn,B.hl,C.hl,C.hp,B.hp]
lemma addOne_eq {w : ℕ} (a r : ℕ) (B C : Vec w) : addOne a r B C=PackedBounds.addOne w a r B.vals C.vals := by
  unfold addOne PackedBounds.addOne
  rw [B.hx,C.hn,B.hl,C.hl,C.hp,B.hp,B.hm]

def mulCheck {w : ℕ} (A B C : Vec w) : Bool :=
  decide (A.len=C.len) && decide (B.len=C.len) &&
  decide (A.mx<2^w) && decide (A.mx*B.mx<2^w) && decide (C.mx<2^w) &&
  (if A.mx*B.mx≤C.mn then true else (List.range C.len).all fun r => mulOne (digit A r) r B C)

def addCheck {w : ℕ} (A B C : Vec w) : Bool :=
  decide (A.len=C.len) && decide (B.len=C.len) &&
  decide (A.mx<2^w) && decide (A.mx+B.mx<2^w) && decide (C.mx<2^w) &&
  (if A.mx+B.mx≤C.mn then true else (List.range C.len).all fun r => let a:=digit A r; if a=0 then true else addOne a r B C)

/-- Same verified check, with no list indexing or reconstruction in the packed comparison loop. -/
theorem mulCheck_implies {w : ℕ} (A B C : Vec w) (hc : mulCheck A B C = true) :
    PackedBounds.mulCheck w A.vals B.vals C.vals = true := by
  simp only [mulCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hA⟩,hab⟩,hC⟩,h⟩ := hc
  simp only [PackedBounds.mulCheck,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨by rw [←A.hl,←C.hl]; exact ha,by rw [←B.hl,←C.hl]; exact hb⟩,
    by rw [←A.hx,←B.hx]; exact hab⟩,by rw [←C.hx]; exact hC⟩,?_⟩
  rw [←A.hx,←B.hx,←C.hn,←C.hl]
  split at h
  · rename_i hmax
    rw [if_pos hmax]
  · split
    · rfl
    · apply List.all_eq_true.mpr
      intro r hr
      have hrow := List.all_eq_true.mp h r hr
      have hri : r<A.len := by rw [ha]; exact List.mem_range.mp hr
      rw [digit_eq A hA r hri,mulOne_eq] at hrow
      rw [List.getElem?_eq_getElem (by rw [←A.hl]; exact hri),Option.getD_some]
      exact hrow

theorem addCheck_implies {w : ℕ} (A B C : Vec w) (hc : addCheck A B C = true) :
    PackedBounds.addCheck w A.vals B.vals C.vals = true := by
  simp only [addCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hA⟩,hab⟩,hC⟩,h⟩ := hc
  simp only [PackedBounds.addCheck,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨by rw [←A.hl,←C.hl]; exact ha,by rw [←B.hl,←C.hl]; exact hb⟩,
    by rw [←A.hx,←B.hx]; exact hab⟩,by rw [←C.hx]; exact hC⟩,?_⟩
  rw [←A.hx,←B.hx,←C.hn,←C.hl]
  split at h
  · rename_i hmax
    rw [if_pos hmax]
  · split
    · rfl
    · apply List.all_eq_true.mpr
      intro r hr
      have hrow := List.all_eq_true.mp h r hr
      have hri : r<A.len := by rw [ha]; exact List.mem_range.mp hr
      rw [List.getElem?_eq_getElem (by rw [←A.hl]; exact hri),Option.getD_some]
      rw [digit_eq A hA r hri] at hrow
      by_cases hz : A.vals[r]'(by rw [←A.hl]; exact hri)=0
      · simp [hz]
      · simp only [if_neg hz,addOne_eq] at hrow ⊢
        exact hrow

end PackedVec
namespace FamilyGuard
open PackedBounds PackedVec

lemma pack_zero (w n : ℕ) : pack w (List.replicate n 0)=0 := by
 induction n with
 | zero => rfl
 | succ n ih => simp [List.replicate_succ,pack,ih]

lemma pack_zipAdd (w : ℕ) (xs ys : List ℕ) (h : xs.length=ys.length) :
    pack w (List.zipWith (·+·) xs ys)=pack w xs+pack w ys := by
 induction xs generalizing ys with
 | nil => cases ys <;> simp_all [pack]
 | cons x xs ih =>
   cases ys with
   | nil => simp at h
   | cons y ys => simp [pack,ih ys (by simpa using h)]; ring

def aligned (xs : List ℕ) (t : ℕ) : List ℕ :=
  xs.reverse.drop (xs.length-1-t) ++ List.replicate (xs.length-1-t) 0

lemma aligned_len (xs : List ℕ) (t : ℕ) : (aligned xs t).length=xs.length := by
  simp only [aligned,List.length_append,List.length_drop,List.length_reverse,List.length_replicate]
  omega

lemma aligned_get (xs : List ℕ) (t i : ℕ) (ht : t<xs.length) (hi : i≤t) :
   (aligned xs t)[i]'(by rw [aligned_len]; omega) = xs[t-i]'(by omega) := by
  unfold aligned
  rw [List.getElem_append_left (by simp only [List.length_drop,List.length_reverse]; omega),List.getElem_drop,List.getElem_reverse]
  congr 1
  try simp only [List.length_reverse]
  omega

lemma pack_aligned (w : ℕ) (xs : List ℕ) (t : ℕ) (ht : t<xs.length)
    (h : ∀ x∈xs,x<2^(w+1)) : pack w (aligned xs t) = pack w xs.reverse / 2^((w+1)*(xs.length-1-t)) := by
  let sh := xs.length-1-t
  have hsh : (xs.reverse.take sh).length=sh := by simp only [List.length_take,List.length_reverse]; exact min_eq_left (by omega)
  have hp := pack_append w (xs.reverse.take sh) (xs.reverse.drop sh)
  rw [List.take_append_drop,hsh] at hp
  have hlo : pack w (xs.reverse.take sh) < 2^((w+1)*sh) := by
    have HH := pack_lt w (xs.reverse.take sh) (fun x hx => h x (List.mem_reverse.mp (List.mem_of_mem_take hx)))
    simpa only [hsh] using HH
  unfold aligned
  change pack w (xs.reverse.drop sh ++ List.replicate sh 0) = _
  rw [pack_append,pack_zero,Nat.mul_zero,zero_add,hp,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hlo,add_zero]

def packedCheck (w : ℕ) (xs : List ℕ) (t k mask : ℕ) : Bool :=
  let z := (2^w-k)*pack w (List.replicate xs.length 1)+pack w xs+
    pack w xs.reverse/2^((w+1)*(xs.length-1-t))
  (((z &&& mask) ||| (2^w ||| 2^((w+1)*t+w))) == mask)

/-- A selected guard bit certifies the corresponding complement-pair sum. The endpoint bits may be ignored. -/
theorem packedCheck_sound {w : ℕ} {xs : List ℕ} {t k mask i : ℕ}
    (ht : t<xs.length) (hi : 0 < i ∧ i < t) (hk : k≤2^w)
    (hB : ∀ x∈xs,2*x<2^w) (hmask : mask.testBit ((w+1)*i+w)=true)
    (hc : packedCheck w xs t k mask=true) : k≤xs[i]'(by omega)+xs[t-i]'(by omega) := by
  let al:=aligned xs t
  let ys:=List.zipWith (·+·) xs al
  let Zs:=ys.map (fun x=>x+(2^w-k))
  let Z:=(2^w-k)*pack w (List.replicate xs.length 1)+pack w xs+
    pack w xs.reverse/2^((w+1)*(xs.length-1-t))
  have hlen : al.length=xs.length := aligned_len _ _
  have hylen : ys.length=xs.length := by simp [ys,List.length_zipWith,hlen]
  have hZlen : Zs.length=xs.length := by simp [Zs,hylen]
  have hp : Z=pack w Zs := by
    dsimp [Z,Zs]
    rw [←pack_aligned w xs t ht (fun x hx => (show x<2^w from by have hh:=hB x hx; omega).trans (Nat.pow_lt_pow_right (by decide) (by omega))),pack_add_const,hylen,pack_zipAdd _ _ _ hlen.symm]
    ring
  have hAl : ∀ x∈al,2*x<2^w := by
    intro x hx
    unfold al aligned at hx
    rcases List.mem_append.mp hx with h|h
    · exact hB x (List.mem_reverse.mp (List.mem_of_mem_drop h))
    · have he : x=0 := (List.mem_replicate.mp h).2
      subst x
      positivity
  have hd : ∀ x∈Zs, x<2^(w+1) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    dsimp [Zs,ys]
    have hxj : j<xs.length := by omega
    have haj : j<al.length := by omega
    have hx₀ := hB xs[j] (List.getElem_mem hxj)
    have hx₁ := hAl al[j] (List.getElem_mem haj)
    rw [List.getElem_map,List.getElem_zipWith,pow_succ]
    rw [Nat.mul_comm, two_mul]
    omega
  have hb := congrArg (fun z => z.testBit ((w+1)*i+w)) (beq_iff_eq.mp hc)
  rw [hmask] at hb
  change (((Z &&& mask) ||| (2^w ||| 2^((w+1)*t+w)))).testBit ((w+1)*i+w)=true at hb
  rw [Nat.testBit_or,Nat.testBit_and,hmask,Bool.and_true,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow] at hb
  have hne₁ : w≠(w+1)*i+w := by
    have hpos : 0<(w+1)*i := Nat.mul_pos (by omega) hi.1
    omega
  have hne₂ : (w+1)*t+w≠(w+1)*i+w := by
    have hlt := Nat.mul_lt_mul_of_pos_left hi.2 (by omega : 0<w+1)
    omega
  simp only [hne₁,hne₂,decide_false,Bool.or_false] at hb
  have hdiv : (Z/2^((w+1)*i)).testBit w=true := by rw [Nat.testBit_div_two_pow,Nat.add_comm]; exact hb
  have hmod : ((Z/2^((w+1)*i))%2^(w+1)).testBit w=true := by
    simp [Nat.testBit_mod_two_pow, show w < w+1 by omega,hdiv]
  rw [hp,pack_get w Zs hd i (by omega)] at hmod
  have hge := Nat.ge_two_pow_of_testBit hmod
  change 2^w≤Zs[i]'(by omega) at hge
  dsimp [Zs,ys] at hge
  rw [List.getElem_map,List.getElem_zipWith,aligned_get xs t i ht (by omega)] at hge
  omega

end FamilyGuard
namespace FamilyWord
open PackedBounds FamilyGuard

def unpack (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => x%2^(w+1) :: unpack w n (x/2^(w+1))

lemma unpack_length (w n x : ℕ) : (unpack w n x).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [unpack,ih]

lemma unpack_bounded (w n x : ℕ) : ∀ a∈unpack w n x, a<2^(w+1) := by
  induction n generalizing x with
  | zero => simp [unpack]
  | succ n ih =>
    intro a ha
    rcases List.mem_cons.mp ha with h|h
    · subst a; exact Nat.mod_lt _ (by positivity)
    · exact ih _ _ h

lemma pack_unpack (w n x : ℕ) (hx : x < 2^((w+1)*n)) : pack w (unpack w n x)=x := by
  induction n generalizing x with
  | zero => simp [unpack,pack] at *; omega
  | succ n ih =>
    have hy : x/2^(w+1)<2^((w+1)*n) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).2
      rwa [Nat.mul_succ,pow_add] at hx
    rw [unpack,pack,ih _ hy]
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)

lemma unpack_pack (w : ℕ) (xs : List ℕ) (h : ∀ x∈xs,x<2^(w+1)) : unpack w xs.length (pack w xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y∈xs,y<2^(w+1) := fun y hy => h y (by simp [hy])
    rw [List.length_cons,unpack,pack,Nat.mul_add_mod,Nat.mod_eq_of_lt hx,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hx,add_zero,ih ht]

lemma unpack_get (w n x i : ℕ) (hi : i<n) :
    (unpack w n x)[i]'(by rwa [unpack_length]) = (x/2^((w+1)*i))%2^(w+1) := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [unpack]
    | succ i =>
      change (unpack w n (x/2^(w+1)))[i]'(by rw [unpack_length]; omega) = _
      rw [ih _ i (by omega),Nat.mul_succ,pow_add _ ((w+1)*i) (w+1),Nat.mul_comm (2^((w+1)*i)),Nat.div_div_eq_div_mul]

lemma unpack_split (w l h x : ℕ) (hx : x<2^((w+1)*(l+h))) :
    unpack w (l+h) x = unpack w l (x%2^((w+1)*l)) ++ unpack w h (x/2^((w+1)*l)) := by
  let y:=unpack w l (x%2^((w+1)*l)) ++ unpack w h (x/2^((w+1)*l))
  have hlen : y.length=l+h := by simp [y,unpack_length]
  have hy : ∀ a∈y,a<2^(w+1) := by
    intro a ha
    rcases List.mem_append.mp ha with h|h <;> exact unpack_bounded _ _ _ _ h
  have hilo : x/2^((w+1)*l)<2^((w+1)*h) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    rw [←pow_add]
    convert hx using 2 <;> ring
  have hp : pack w y=x := by
    unfold y
    rw [pack_append,unpack_length,pack_unpack _ _ _ hilo,pack_unpack _ _ _ (Nat.mod_lt _ (by positivity))]
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  have H := unpack_pack w y hy
  rw [hlen,hp] at H
  exact H

/-- Expand packed digits to a new stride, with optional reversal, in logarithmic-depth recursion. -/
def convertWord (src dst : ℕ) (rev : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0,_,x => x
  | f+1,n,x =>
    if n≤1 then x else
      let l:=n/2
      let h:=n-l
      let lo:=x%2^((src+1)*l)
      let hi:=x/2^((src+1)*l)
      let a:=convertWord src dst rev f l lo
      let b:=convertWord src dst rev f h hi
      if rev then 2^((dst+1)*h)*a+b else 2^((dst+1)*l)*b+a

theorem convertWord_correct (src dst f n x : ℕ) (rev : Bool) (hn : n≤2^f) (hx : x<2^((src+1)*n)) :
    convertWord src dst rev f n x=pack dst (if rev then (unpack src n x).reverse else unpack src n x) := by
  induction f generalizing n x with
  | zero =>
    have hh : n≤1 := by simpa using hn
    interval_cases n
    · have hx0 : x=0 := by simp at hx; omega
      subst x; cases rev <;> rfl
    · have h' : x<2^(src+1) := by simpa using hx
      cases rev <;> simp [convertWord,unpack,pack,Nat.mod_eq_of_lt h']
  | succ f ih =>
    rw [convertWord]
    split
    · rename_i h
      interval_cases n
      · have hx0 : x=0 := by simp at hx; omega
        subst x; cases rev <;> rfl
      · have h' : x<2^(src+1) := by simpa using hx
        cases rev <;> simp [unpack,pack,Nat.mod_eq_of_lt h']
    · let l:=n/2
      let h:=n-l
      have hl : l+h=n := by dsimp [l,h]; omega
      have h₁ : l≤2^f := by dsimp [l]; rw [pow_succ] at hn; omega
      have h₂ : h≤2^f := by dsimp [h,l]; rw [pow_succ] at hn; omega
      have hhi : x/2^((src+1)*l)<2^((src+1)*h) := by
        apply (Nat.div_lt_iff_lt_mul (by positivity)).2
        rw [←pow_add,←Nat.mul_add,show h+l=n by omega]
        exact hx
      have hs := unpack_split src l h x (by rwa [hl])
      rw [hl] at hs
      change (if rev then
        2^((dst+1)*h)*convertWord src dst rev f l (x%2^((src+1)*l))+convertWord src dst rev f h (x/2^((src+1)*l)) else
        2^((dst+1)*l)*convertWord src dst rev f h (x/2^((src+1)*l))+convertWord src dst rev f l (x%2^((src+1)*l))) = _
      rw [ih _ _ h₁ (Nat.mod_lt _ (by positivity)),ih _ _ h₂ hhi,hs]
      cases rev <;> simp [pack_append,List.reverse_append,unpack_length]

lemma ones_mul (w n : ℕ) : (2^(w+1)-1)*pack w (List.replicate n 1)=2^((w+1)*n)-1 := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    let R:=(2:ℕ)^(w+1)
    have hR : 0<R := by dsimp [R]; positivity
    have hpow : 0<R^n := pow_pos hR _
    simp only [List.replicate_succ,pack]
    conv_rhs => rw [Nat.mul_succ,pow_add,pow_mul]
    change (R-1)*(R*pack w (List.replicate n 1)+1)=R^n*R-1
    rw [pow_mul] at ih
    change (R-1)*pack w (List.replicate n 1)=R^n-1 at ih
    calc
      (R-1)*(R*pack w (List.replicate n 1)+1)=R*((R-1)*pack w (List.replicate n 1))+(R-1) := by ring
      _ = R*(R^n-1)+(R-1) := by rw [ih]
      _ = R^n*R-1 := by
        rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_comm R (R^n)]
        have hle : R ≤ R^n*R := by
          have h := Nat.mul_le_mul_right R (show 1≤R^n by omega)
          simpa using h
        omega

def onesFast (w n : ℕ) : ℕ := (2^((w+1)*n)-1)/(2^(w+1)-1)
lemma onesFast_eq (w n : ℕ) : onesFast w n=pack w (List.replicate n 1) := by
  unfold onesFast
  rw [←ones_mul]
  apply Nat.mul_div_cancel_left
  have h : 1<(2:ℕ)^(w+1) := one_lt_pow₀ (by decide) (by omega)
  omega

def wordCheck (w n F R t k mask : ℕ) : Bool :=
  let z := (2^w-k)*onesFast w n+F+R/2^((w+1)*(n-1-t))
  (((z &&& mask) ||| (2^w ||| 2^((w+1)*t+w)))==mask)

theorem wordCheck_eq (w : ℕ) (xs : List ℕ) (t k mask : ℕ) :
    wordCheck w xs.length (pack w xs) (pack w xs.reverse) t k mask=packedCheck w xs t k mask := by
  unfold wordCheck packedCheck
  rw [onesFast_eq]

#print axioms convertWord_correct
#print axioms wordCheck_eq
end FamilyWord
namespace FamilyMask

def repeatBlock (x q : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => 2^q * repeatBlock x q n + x

lemma repeatBlock_lt (x q n : ℕ) (hx : x < 2^q) : repeatBlock x q n < 2^(q*n) := by
 induction n with
 | zero => simp [repeatBlock]
 | succ n ih =>
   rw [repeatBlock,Nat.mul_succ,pow_add]
   calc
     2^q * repeatBlock x q n+x < 2^q*(repeatBlock x q n+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
     _ ≤ 2^q*2^(q*n) := Nat.mul_le_mul_left _ (by omega)
     _ = 2^(q*n)*2^q := Nat.mul_comm _ _

lemma repeatBlock_bit (x q n j i : ℕ) (hx : x<2^q) (hi : i<q) (hj : j<n) :
 (repeatBlock x q n).testBit (q*j+i) = x.testBit i := by
 induction j generalizing n with
 | zero =>
   cases n with
   | zero => omega
   | succ n => simp only [repeatBlock,Nat.mul_zero,zero_add,Nat.testBit_two_pow_mul_add _ hx,if_pos hi]
 | succ j ih =>
   cases n with
   | zero => omega
   | succ n =>
     rw [repeatBlock,Nat.testBit_two_pow_mul_add _ hx,Nat.mul_succ]
     have hge : ¬ q*j+q+i<q := by omega
     rw [if_neg hge]
     have heq : q*j+q+i-q=q*j+i := by omega
     rw [heq]
     exact ih n (by omega)

abbrev Box := List (ℕ×ℕ)
def extent : Box → ℕ
 | [] => 1
 | (r,_)::bs => r*extent bs

def rank : Box → List ℕ → ℕ
 | (r,a)::bs,b::cs => b*extent bs+rank bs cs
 | _,_ => 0

def alphaRank : Box → ℕ
 | [] => 0
 | (_,a)::bs => a*extent bs+alphaRank bs

def comp : Box → List ℕ → List ℕ
 | (_,a)::bs,b::cs => (a-b)::comp bs cs
 | _,_ => []

def Inside : Box → List ℕ → Prop
 | [],[] => True
 | (r,a)::bs,b::cs => b≤a ∧ a<r ∧ Inside bs cs
 | _,_ => False

def mask (w : ℕ) : Box → ℕ
 | [] => 2^w
 | (_,a)::bs => repeatBlock (mask w bs) ((w+1)*extent bs) (a+1)

lemma rank_lt {bs : Box} {cs : List ℕ} (h : Inside bs cs) : rank bs cs < extent bs := by
 induction bs generalizing cs with
 | nil => cases cs <;> simp_all [Inside,rank,extent]
 | cons f bs ih =>
   rcases f with ⟨r,a⟩
   cases cs with
   | nil => simp [Inside] at h
   | cons b cs =>
     obtain ⟨hba,har,ht⟩ := h
     have hlt := ih ht
     simp only [rank,extent]
     calc
       b*extent bs+rank bs cs < b*extent bs+extent bs := Nat.add_lt_add_left hlt _
       _ = (b+1)*extent bs := by ring
       _ ≤ r*extent bs := Nat.mul_le_mul_right _ (by omega)

lemma mask_lt (w : ℕ) {bs : Box} {cs : List ℕ} (h : Inside bs cs) :
 mask w bs < 2^((w+1)*extent bs) := by
 induction bs generalizing cs with
 | nil => simp only [mask,extent,Nat.mul_one]; exact Nat.pow_lt_pow_right (by decide) (by omega)
 | cons f bs ih =>
   rcases f with ⟨r,a⟩
   cases cs with
   | nil => simp [Inside] at h
   | cons b cs =>
     obtain ⟨_,har,ht⟩ := h
     simp only [mask,extent]
     refine (repeatBlock_lt _ _ _ (ih ht)).trans_le ?_
     apply Nat.pow_le_pow_right (by decide)
     calc
       ((w+1)*extent bs)*(a+1) ≤ ((w+1)*extent bs)*r := Nat.mul_le_mul_left _ (by omega)
       _ = _ := by ring

theorem mask_bit (w : ℕ) {bs : Box} {cs : List ℕ} (h : Inside bs cs) :
 (mask w bs).testBit ((w+1)*rank bs cs+w)=true := by
 induction bs generalizing cs with
 | nil => cases cs <;> simp_all [Inside,mask,rank,Nat.testBit_two_pow]
 | cons f bs ih =>
   rcases f with ⟨r,a⟩
   cases cs with
   | nil => simp [Inside] at h
   | cons b cs =>
     obtain ⟨hba,har,ht⟩ := h
     have hlt := rank_lt ht
     have hidx : (w+1)*rank bs cs+w < (w+1)*extent bs := by
       have hle := Nat.mul_le_mul_left (w+1) (show rank bs cs+1≤extent bs from by omega)
       rw [Nat.mul_add,Nat.mul_one] at hle
       omega
     simp only [mask,rank]
     rw [show (w+1)*(b*extent bs+rank bs cs)+w = ((w+1)*extent bs)*b+((w+1)*rank bs cs+w) by ring]
     rw [repeatBlock_bit _ _ _ _ _ (mask_lt w ht) hidx (by omega)]
     exact ih ht

lemma comp_inside {bs : Box} {cs : List ℕ} (h : Inside bs cs) : Inside bs (comp bs cs) := by
 induction bs generalizing cs with
 | nil => cases cs <;> simp_all [Inside,comp]
 | cons f bs ih =>
   rcases f with ⟨r,a⟩
   cases cs with
   | nil => simp [Inside] at h
   | cons b cs =>
     obtain ⟨hba,har,ht⟩ := h
     exact ⟨by omega,har,ih ht⟩

lemma rank_comp {bs : Box} {cs : List ℕ} (h : Inside bs cs) : rank bs cs+rank bs (comp bs cs)=alphaRank bs := by
 induction bs generalizing cs with
 | nil => cases cs <;> simp_all [Inside,rank,comp,alphaRank]
 | cons f bs ih =>
   rcases f with ⟨r,a⟩
   cases cs with
   | nil => simp [Inside] at h
   | cons b cs =>
     obtain ⟨hba,har,ht⟩ := h
     have hsum := ih ht
     simp only [rank,comp,alphaRank]
     calc
       b*extent bs+rank bs cs+((a-b)*extent bs+rank bs (comp bs cs)) =
         (b+(a-b))*extent bs+(rank bs cs+rank bs (comp bs cs)) := by ring
       _ = _ := by rw [hsum,Nat.add_sub_of_le hba]

end FamilyMask
namespace FamilyFactor
open FamilyMask

structure Dim where
  p : ℕ
  r : ℕ
  a : ℕ
  w : ℕ

def box (ds : List Dim) : Box := ds.map fun d => (d.r,d.a)
def alpha (ds : List Dim) : List ℕ := ds.map Dim.a

def value : List Dim → List ℕ → ℕ
 | d::ds,b::bs => d.p^b*value ds bs
 | _,_ => 1

def weight : List Dim → List ℕ → ℕ
 | d::ds,b::bs => d.w*b+weight ds bs
 | _,_ => 0

def Valid (ds : List Dim) : Prop := ∀ d∈ds, Nat.Prime d.p ∧ d.a<d.r

lemma alpha_inside {ds : List Dim} (h : Valid ds) : Inside (box ds) (alpha ds) := by
 induction ds with
 | nil => trivial
 | cons d ds ih =>
   exact ⟨le_rfl,(h d (by simp)).2,ih (fun x hx => h x (by simp [hx]))⟩

lemma divisor_inside {ds : List Dim} (h : Valid ds) {x : ℕ} (hx : x ∣ value ds (alpha ds)) :
    ∃ bs, Inside (box ds) bs ∧ value ds bs=x := by
 induction ds generalizing x with
 | nil =>
   have hx1 : x=1 := Nat.dvd_one.mp hx
   exact ⟨[],trivial,hx1.symm⟩
 | cons d ds ih =>
   have hd := h d (by simp)
   change x ∣ d.p^d.a*value ds (alpha ds) at hx
   obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hx
   obtain ⟨b,hb,rfl⟩ := (Nat.dvd_prime_pow hd.1).mp hu
   obtain ⟨cs,hcs,he⟩ := ih (fun z hz => h z (by simp [hz])) hv
   exact ⟨b::cs,⟨hb,hd.2,hcs⟩,by simp [value,he]⟩

lemma value_comp {ds : List Dim} {bs : List ℕ} (h : Inside (box ds) bs) :
    value ds bs*value ds (comp (box ds) bs)=value ds (alpha ds) := by
 induction ds generalizing bs with
 | nil => cases bs <;> simp_all [box,Inside,value,comp,alpha]
 | cons d ds ih =>
   cases bs with
   | nil => simp [box,Inside] at h
   | cons b bs =>
     obtain ⟨hb,_,ht⟩ := h
     change (d.p^b*value ds bs)*(d.p^(d.a-b)*value ds (comp (box ds) bs)) = d.p^d.a*value ds (alpha ds)
     calc
       _ = (d.p^b*d.p^(d.a-b))*(value ds bs*value ds (comp (box ds) bs)) := by ring
       _ = _ := by rw [←pow_add,Nat.add_sub_of_le hb,ih ht]

lemma weight_comp {ds : List Dim} {bs : List ℕ} (h : Inside (box ds) bs) :
    weight ds bs+weight ds (comp (box ds) bs)=weight ds (alpha ds) := by
 induction ds generalizing bs with
 | nil => cases bs <;> simp_all [box,Inside,weight,comp,alpha]
 | cons d ds ih =>
   cases bs with
   | nil => simp [box,Inside] at h
   | cons b bs =>
     obtain ⟨hb,_,ht⟩ := h
     change (d.w*b+weight ds bs)+(d.w*(d.a-b)+weight ds (comp (box ds) bs))=d.w*d.a+weight ds (alpha ds)
     calc
       _ = d.w*(b+(d.a-b))+(weight ds bs+weight ds (comp (box ds) bs)) := by ring
       _ = _ := by rw [Nat.add_sub_of_le hb,ih ht]

lemma rank_zero_value_one {ds : List Dim} {bs : List ℕ} (h : Inside (box ds) bs)
    (hz : rank (box ds) bs=0) : value ds bs=1 := by
 induction ds generalizing bs with
 | nil => rfl
 | cons d ds ih =>
   cases bs with
   | nil => simp [box,Inside] at h
   | cons b bs =>
     obtain ⟨hb,hr,ht⟩ := h
     have hext : 0<extent (box ds) := by exact Nat.lt_of_le_of_lt (Nat.zero_le _) (rank_lt ht)
     change b*extent (box ds)+rank (box ds) bs=0 at hz
     have hm : b*extent (box ds)=0 := by omega
     have hb0 : b=0 := (Nat.mul_eq_zero.mp hm).resolve_right (by omega)
     have hbr : rank (box ds) bs=0 := by omega
     simp [value,hb0,ih ht hbr]

def decode : Box → ℕ → List ℕ
 | [] , _ => []
 | _::bs,i => i/extent bs :: decode bs (i%extent bs)

lemma decode_rank {bs : Box} {cs : List ℕ} (h : Inside bs cs) : decode bs (rank bs cs)=cs := by
 induction bs generalizing cs with
 | nil => cases cs <;> simp_all [decode,Inside]
 | cons d bs ih =>
   rcases d with ⟨r,a⟩
   cases cs with
   | nil => simp [Inside] at h
   | cons b cs =>
     obtain ⟨_,_,ht⟩ := h
     have hh:=rank_lt ht
     simp only [decode,rank]
     rw [Nat.mul_comm b, Nat.mul_add_div (by omega),Nat.div_eq_of_lt hh,add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hh,ih ht]

lemma alphaRank_eq (ds : List Dim) : rank (box ds) (alpha ds)=alphaRank (box ds) := by
 induction ds with
 | nil => rfl
 | cons d ds ih =>
   change d.a*extent (box ds)+rank (box ds) (alpha ds)=d.a*extent (box ds)+alphaRank (box ds)
   rw [ih]

/-- Every proper factor pair of a given box value has complementary, strictly interior ranks. -/
theorem proper_factor_pair {ds : List Dim} (h : Valid ds) {x y : ℕ}
    (hx : 1<x) (hy : 1<y) (hm : x*y=value ds (alpha ds)) :
    ∃ bs, Inside (box ds) bs ∧ value ds bs=x ∧ value ds (comp (box ds) bs)=y ∧
      0<rank (box ds) bs ∧ rank (box ds) bs<alphaRank (box ds) := by
  obtain ⟨bs,hbs,hxval⟩ := divisor_inside h ⟨y,hm.symm⟩
  have hc := value_comp hbs
  rw [hxval,←hm] at hc
  have hyval : value ds (comp (box ds) bs)=y := Nat.eq_of_mul_eq_mul_left (by omega) hc
  have hpos : 0<rank (box ds) bs := by
    by_contra! h0
    have hh:=rank_zero_value_one hbs (by omega)
    omega
  have hcpos : 0<rank (box ds) (comp (box ds) bs) := by
    by_contra! h0
    have hh:=rank_zero_value_one (comp_inside hbs) (by omega)
    omega
  have hsum:=rank_comp hbs
  exact ⟨bs,hbs,hxval,hyval,hpos,by omega⟩

#print axioms proper_factor_pair
#print axioms weight_comp
#print axioms decode_rank
end FamilyFactor
namespace FamilyWeighted
open FamilyMask FamilyFactor FamilyGuard FamilyWord PackedBounds

/-- A single packed comparison certifies every proper factor pair, with an
additive weight on the prime-exponent coordinates of the divisor box. -/
theorem bound {ds : List Dim} {xs : List ℕ} {w O k x y : ℕ}
    (hd : Valid ds) (hx : 1<x) (hy : 1<y)
    (hm : x*y=value ds (alpha ds))
    (hlen : xs.length=extent (box ds))
    (hB : ∀ z∈xs,2*z<2^w)
    (hk : k-1+2*O-weight ds (alpha ds)≤2^w)
    (hc : wordCheck w xs.length (pack w xs) (pack w xs.reverse)
      (alphaRank (box ds)) (k-1+2*O-weight ds (alpha ds)) (mask w (box ds))=true) :
    ∃ i j : ℕ, ∃ hi : i<xs.length, ∃ hj : j<xs.length,
      value ds (decode (box ds) i)=x ∧ value ds (decode (box ds) j)=y ∧
      k ≤ (weight ds (decode (box ds) i)+xs[i]-O)+
          (weight ds (decode (box ds) j)+xs[j]-O)+1 := by
  obtain ⟨bs,hbs,hxv,hyv,hip,hit⟩ := proper_factor_pair hd hx hy hm
  let i := rank (box ds) bs
  let j := rank (box ds) (comp (box ds) bs)
  have hsum : i+j=alphaRank (box ds) := rank_comp hbs
  have hi : i<xs.length := by rw [hlen]; exact rank_lt hbs
  have hj : j<xs.length := by rw [hlen]; exact rank_lt (comp_inside hbs)
  have ht : alphaRank (box ds)<xs.length := by
    rw [hlen,←alphaRank_eq]; exact rank_lt (alpha_inside hd)
  rw [wordCheck_eq] at hc
  have hsumR := packedCheck_sound ht ⟨hip,hit⟩ hk hB (mask_bit w hbs) hc
  have hji : alphaRank (box ds)-i=j := by omega
  change k-1+2*O-weight ds (alpha ds)≤xs[i]+xs[alphaRank (box ds)-i] at hsumR
  simp only [hji] at hsumR
  have hsumW := weight_comp hbs
  refine ⟨i,j,hi,hj,?_,?_,?_⟩
  · rw [show decode (box ds) i=bs from decode_rank hbs]; exact hxv
  · rw [show decode (box ds) j=comp (box ds) bs from decode_rank (comp_inside hbs)]; exact hyv
  · rw [show decode (box ds) i=bs from decode_rank hbs,
        show decode (box ds) j=comp (box ds) bs from decode_rank (comp_inside hbs)]
    omega
#print axioms bound
end FamilyWeighted
namespace FamilyCompact
open FamilyMask FamilyFactor FamilyWord FamilyGuard PackedBounds

def digit (src code i : ℕ) : ℕ := (code/2^((src+1)*i))%2^(src+1)

def costAt (ds : List Dim) (src code O i : ℕ) : ℕ :=
  weight ds (decode (box ds) i)+digit src code i-O

def valueAt (ds : List Dim) (i : ℕ) : ℕ := value ds (decode (box ds) i)

lemma digit_lt (src code i : ℕ) : digit src code i < 2^(src+1) :=
  Nat.mod_lt _ (by positivity)

lemma digit_small {src w code i : ℕ} (h : src+2≤w) : 2*digit src code i<2^w := by
  have hd := digit_lt src code i
  have hh : 2^(src+2)≤(2:ℕ)^w := Nat.pow_le_pow_right (by decide) h
  rw [show src+2=src+1+1 by omega,pow_succ] at hh
  omega

theorem check_sound {ds : List Dim} {src w f code O k x y : ℕ}
    (hd : Valid ds) (hx : 1<x) (hy : 1<y) (hm : x*y=value ds (alpha ds))
    (hn : extent (box ds)≤2^f) (hcode : code<2^((src+1)*extent (box ds)))
    (hwidth : src+2≤w) (hk : k-1+2*O-weight ds (alpha ds)≤2^w)
    (hc : wordCheck w (extent (box ds))
        (convertWord src w false f (extent (box ds)) code)
        (convertWord src w true f (extent (box ds)) code)
        (alphaRank (box ds)) (k-1+2*O-weight ds (alpha ds)) (mask w (box ds))=true) :
    ∃ i j : ℕ, i<extent (box ds) ∧ j<extent (box ds) ∧
      valueAt ds i=x ∧ valueAt ds j=y ∧ k≤costAt ds src code O i+costAt ds src code O j+1 := by
  let xs := unpack src (extent (box ds)) code
  have hlen : xs.length=extent (box ds) := unpack_length _ _ _
  have hB : ∀ z∈xs,2*z<2^w := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hz
    have hi' : i<extent (box ds) := by omega
    have hg := unpack_get src _ code i hi'
    change xs[i]=digit src code i at hg
    rw [hg]
    exact digit_small hwidth
  rw [convertWord_correct _ _ _ _ _ _ hn hcode,convertWord_correct _ _ _ _ _ _ hn hcode] at hc
  simp only [Bool.false_eq_true,if_false,if_true] at hc
  change wordCheck w (extent (box ds)) (pack w xs) (pack w xs.reverse)
    (alphaRank (box ds)) (k-1+2*O-weight ds (alpha ds)) (mask w (box ds))=true at hc
  rw [←hlen] at hc
  obtain ⟨i,j,hi,hj,hiv,hjv,hcost⟩ := FamilyWeighted.bound hd hx hy hm hlen hB hk hc
  have hi' : i<extent (box ds) := by omega
  have hj' : j<extent (box ds) := by omega
  have hgi := unpack_get src _ code i hi'
  have hgj := unpack_get src _ code j hj'
  change xs[i]=digit src code i at hgi
  change xs[j]=digit src code j at hgj
  rw [hgi,hgj] at hcost
  exact ⟨i,j,hi',hj',hiv,hjv,hcost⟩

#print axioms check_sound
end FamilyCompact
namespace FamilyShape
open FamilyMask FamilyFactor FamilyCompact FamilyWord

def setAlpha : List Dim → List ℕ → List Dim
 | d::ds,a::as => {d with a:=a}::setAlpha ds as
 | ds,[] => ds
 | [],_ => []

lemma extent_setAlpha (ds : List Dim) (as : List ℕ) :
    extent (box (setAlpha ds as))=extent (box ds) := by
  induction ds generalizing as with
  | nil => cases as <;> rfl
  | cons d ds ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      change d.r*extent (box (setAlpha ds as))=d.r*extent (box ds)
      rw [ih]

lemma decode_setAlpha (ds : List Dim) (as : List ℕ) (i : ℕ) :
    decode (box (setAlpha ds as)) i=decode (box ds) i := by
  induction ds generalizing as i with
  | nil => cases as <;> rfl
  | cons d ds ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      change i/extent (box (setAlpha ds as)) :: decode (box (setAlpha ds as)) (i%extent (box (setAlpha ds as))) =
        i/extent (box ds) :: decode (box ds) (i%extent (box ds))
      rw [extent_setAlpha,ih]

lemma value_setAlpha (ds : List Dim) (as bs : List ℕ) :
    value (setAlpha ds as) bs=value ds bs := by
  induction ds generalizing as bs with
  | nil => cases as <;> rfl
  | cons d ds ih => cases as <;> cases bs <;> simp [setAlpha,value,ih]

lemma weight_setAlpha (ds : List Dim) (as bs : List ℕ) :
    weight (setAlpha ds as) bs=weight ds bs := by
  induction ds generalizing as bs with
  | nil => cases as <;> rfl
  | cons d ds ih => cases as <;> cases bs <;> simp [setAlpha,weight,ih]

lemma valueAt_setAlpha (ds : List Dim) (as : List ℕ) (i : ℕ) :
    valueAt (setAlpha ds as) i=valueAt ds i := by
  simp [valueAt,decode_setAlpha,value_setAlpha]

lemma costAt_setAlpha (ds : List Dim) (as : List ℕ) (src code O i : ℕ) :
    costAt (setAlpha ds as) src code O i=costAt ds src code O i := by
  simp [costAt,decode_setAlpha,weight_setAlpha]

def atIndex (ds : List Dim) (i : ℕ) : List Dim := setAlpha ds (decode (box ds) i)

lemma valid_decode {ds : List Dim} (hd : Valid ds) (i : ℕ)
    (hi : i<extent (box ds)) : Valid (atIndex ds i) := by
  unfold atIndex
  induction ds generalizing i with
  | nil => simp [setAlpha,Valid,decode,box]
  | cons d ds ih =>
    have hd₁ := hd d (by simp)
    have ht : Valid ds := fun x hx => hd x (by simp [hx])
    have hpos : 0<extent (box ds) := by
      change i<d.r*extent (box ds) at hi
      by_contra! h0
      rw [show extent (box ds)=0 by omega,Nat.mul_zero] at hi
      omega
    have hlt : i/extent (box ds)<d.r := by
      apply (Nat.div_lt_iff_lt_mul hpos).2
      change i<d.r*extent (box ds) at hi
      simpa only [Nat.mul_comm] using hi
    have hh := ih ht (i%extent (box ds)) (Nat.mod_lt _ hpos)
    change Valid ({d with a:=i/extent (box ds)}::setAlpha ds (decode (box ds) (i%extent (box ds))))
    intro z hz
    rcases List.mem_cons.mp hz with h|h
    · subst z; exact ⟨hd₁.1,hlt⟩
    · exact hh z h

lemma alpha_atIndex (ds : List Dim) (i : ℕ) :
    alpha (atIndex ds i)=decode (box ds) i := by
  unfold atIndex
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    change i/extent (box ds) :: alpha (setAlpha ds (decode (box ds) (i%extent (box ds)))) =
      i/extent (box ds) :: decode (box ds) (i%extent (box ds))
    rw [ih]

lemma value_atIndex (ds : List Dim) (i : ℕ) :
    value (atIndex ds i) (alpha (atIndex ds i)) = valueAt ds i := by
  rw [alpha_atIndex]; exact value_setAlpha _ _ _

lemma weight_atIndex (ds : List Dim) (i : ℕ) :
    weight (atIndex ds i) (alpha (atIndex ds i)) = weight ds (decode (box ds) i) := by
  rw [alpha_atIndex]; exact weight_setAlpha _ _ _

theorem atIndex_factor_bound {ds : List Dim} {i src w f code O k x y : ℕ}
    (hd : Valid ds) (hi : i<extent (box ds)) (hx : 1<x) (hy : 1<y) (hm : x*y=valueAt ds i)
    (hn : extent (box ds)≤2^f) (hcode : code<2^((src+1)*extent (box ds)))
    (hwidth : src+2≤w)
    (hk : k-1+2*O-weight ds (decode (box ds) i)≤2^w)
    (hc : wordCheck w (extent (box ds))
        (convertWord src w false f (extent (box ds)) code)
        (convertWord src w true f (extent (box ds)) code)
        (alphaRank (box (atIndex ds i))) (k-1+2*O-weight ds (decode (box ds) i))
        (mask w (box (atIndex ds i)))=true) :
    ∃ u v : ℕ, u<extent (box ds) ∧ v<extent (box ds) ∧
      valueAt ds u=x ∧ valueAt ds v=y ∧ k≤costAt ds src code O u+costAt ds src code O v+1 := by
  let t := atIndex ds i
  have hd' : Valid t := valid_decode hd i hi
  have he : extent (box t)=extent (box ds) := extent_setAlpha _ _
  have hw : weight t (alpha t)=weight ds (decode (box ds) i) := weight_atIndex _ _
  have hv : value t (alpha t)=valueAt ds i := value_atIndex _ _
  have hm' : x*y=value t (alpha t) := hm.trans hv.symm
  have hcheck := FamilyCompact.check_sound (ds:=t) hd' hx hy hm'
    (he ▸ hn) (by simpa only [he] using hcode) hwidth (by rwa [hw])
    (by simpa only [he,hw] using hc)
  simpa only [t,atIndex,extent_setAlpha,valueAt_setAlpha,costAt_setAlpha] using hcheck

#print axioms atIndex_factor_bound
end FamilyShape
namespace AuthoritativeLookup
structure Claim where
  m : Nat
  k : Nat
def slotCheck (N : Nat) (atSlot : Nat → Claim) (m k i : Nat) : Bool :=
  decide (i < N) && decide (0 < m) && decide ((atSlot i).m=m) && decide (k ≤ (atSlot i).k)
def lookupCheck (N : Nat) (atSlot : Nat → Claim) (hashes : Nat → List Nat) (m k : Nat) : Bool :=
  (hashes m).any (slotCheck N atSlot m k)
theorem lookupCheck_sound {N : Nat} {atSlot : Nat → Claim} {hashes : Nat → List Nat}
    {m k : Nat} (h : lookupCheck N atSlot hashes m k=true) :
    ∃ i, i<N ∧ 0<m ∧ (atSlot i).m=m ∧ k≤(atSlot i).k := by
  unfold lookupCheck at h
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  simp only [slotCheck,Bool.and_eq_true,decide_eq_true_eq] at hi
  exact ⟨i,hi.1.1.1,hi.1.1.2,hi.1.2,hi.2⟩
def candidate (N : Nat) (atSlot : Nat → Claim) (m i : Nat) : Nat :=
  if i<N ∧ 0<m ∧ (atSlot i).m=m then (atSlot i).k else 0
def lookupBound (N : Nat) (atSlot : Nat → Claim) (hashes : Nat → List Nat) (m : Nat) : Nat :=
  ((hashes m).map (candidate N atSlot m)).foldr max 0
theorem foldr_max_sound (xs : List Nat) {k : Nat} (hk : 0<k) (h : k≤xs.foldr max 0) :
    ∃ x ∈ xs, k≤x := by
  induction xs with
  | nil => simp at h; omega
  | cons x xs ih =>
    simp only [List.foldr_cons] at h
    by_cases hx : k≤x
    · exact ⟨x,by simp,hx⟩
    · have ht : k≤xs.foldr max 0 := by omega
      obtain ⟨y,hy,hyk⟩ := ih ht
      exact ⟨y,by simp [hy],hyk⟩
theorem lookupBound_sound {N : Nat} {atSlot : Nat → Claim} {hashes : Nat → List Nat}
    {m k : Nat} (hk : 0<k) (h : k≤lookupBound N atSlot hashes m) :
    ∃ i, i<N ∧ 0<m ∧ (atSlot i).m=m ∧ k≤(atSlot i).k := by
  unfold lookupBound at h
  obtain ⟨x,hx,hxk⟩ := foldr_max_sound _ hk h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  unfold candidate at hxk
  split at hxk
  · rename_i hi
    exact ⟨i,hi.1,hi.2.1,hi.2.2,hxk⟩
  · omega
#print axioms lookupBound_sound
end AuthoritativeLookup
namespace GlobalCertificate

/-- A finite certificate row gives a number and the largest excluded cost. -/
structure Claim where
  m : ℕ
  k : ℕ

/-- The same global table can certify both generated mixed-radix slots and
external sparse claims. No acyclicity check is needed: every recursive use
is checked to be on a strictly smaller number. -/
def Below (Reachable : ℕ → ℕ → Prop) (N : ℕ) (atSlot : ℕ → Claim) (M : ℕ) : Prop :=
  ∀ i<N, (atSlot i).m<M → ¬ Reachable (atSlot i).m (atSlot i).k

theorem all_of_local {Reachable : ℕ → ℕ → Prop} {N : ℕ} {atSlot : ℕ → Claim}
    (localProof : ∀ i<N, Below Reachable N atSlot (atSlot i).m →
      ¬ Reachable (atSlot i).m (atSlot i).k) :
    ∀ i<N, ¬ Reachable (atSlot i).m (atSlot i).k := by
  suffices h : ∀ m, ∀ i<N, (atSlot i).m=m → ¬ Reachable (atSlot i).m (atSlot i).k by
    intro i hi
    exact h _ i hi rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hi he
    apply localProof i hi
    intro j hj hlt
    exact ih _ (by omega) j hj rfl

/-- A lower bound remains valid when decreasing the forbidden budget. -/
lemma use_bound {Reachable : ℕ → ℕ → Prop}
    (mono : ∀ {m a b}, Reachable m a → a≤b → Reachable m b)
    {N : ℕ} {atSlot : ℕ → Claim} {M m k : ℕ}
    (ih : Below Reachable N atSlot M) (hm : m<M)
    (witness : ∃ i<N, (atSlot i).m=m ∧ k≤(atSlot i).k) :
    ¬ Reachable m k := by
  obtain ⟨i,hi,he,hk⟩ := witness
  intro hr
  exact ih i hi (by omega) (he ▸ mono hr hk)

/-- It suffices to establish the local splitting inequalities. A verifier can
provide them by any sound exact method (explicit splits, packed masks, etc.). -/
theorem local_of_splits {Reachable : ℕ → ℕ → Prop}
    (split : ∀ {m k}, 2≤m → Reachable m k →
       ∃ x y a b, x<m ∧ y<m ∧ 0<x ∧ 0<y ∧ a+b=k ∧
         Reachable x a ∧ Reachable y b ∧ (x+y=m ∨ (1<x ∧ 1<y ∧ x*y=m)))
    {m k : ℕ} (hm : 2≤m)
    (lower : ℕ → ℕ)
    (valid : ∀ v<m, ∀ c, Reachable v c → lower v<c)
    (sum : ∀ x y, 0<x → 0<y → x+y=m → k≤lower x+lower y+1)
    (mul : ∀ x y, 1<x → 1<y → x*y=m → k≤lower x+lower y+1) :
    ¬ Reachable m k := by
  intro hr
  obtain ⟨x,y,a,b,hx,hy,hxp,hyp,hab,hrx,hry,h⟩ := split hm hr
  have h₁ := valid x hx a hrx
  have h₂ := valid y hy b hry
  rcases h with h|⟨hxp',hyp',h⟩
  · have := sum x y hxp hyp h; omega
  · have := mul x y hxp' hyp' h; omega

#print axioms all_of_local
#print axioms use_bound
#print axioms local_of_splits
end GlobalCertificate
namespace UnifiedCertificate
open FamilyMask FamilyFactor FamilyCompact FamilyShape FamilyWord
open AuthoritativeLookup

/-- The dense divisor box and a sparse checked lookup table share one induction. -/
structure Cert where
  dims : List Dim
  code : ℕ
  src : ℕ
  offset : ℕ
  nSparse : ℕ
  sparse : ℕ → AuthoritativeLookup.Claim
  hashes : ℕ → List ℕ

def Cert.N (C : Cert) : ℕ := extent (box C.dims)
def Cert.total (C : Cert) : ℕ := C.N+C.nSparse
def Cert.atSlot (C : Cert) (i : ℕ) : GlobalCertificate.Claim :=
  if i<C.N then ⟨valueAt C.dims i,costAt C.dims C.src C.code C.offset i⟩
  else ⟨(C.sparse (i-C.N)).m,(C.sparse (i-C.N)).k⟩

def Below (Reachable : ℕ → ℕ → Prop) (C : Cert) (M : ℕ) :=
  GlobalCertificate.Below Reachable C.total C.atSlot M

lemma family_below {Reachable : ℕ → ℕ → Prop} {C : Cert} {M i : ℕ}
    (ih : Below Reachable C M) (hi : i<C.N) (hm : valueAt C.dims i<M) :
    ¬ Reachable (valueAt C.dims i) (costAt C.dims C.src C.code C.offset i) := by
  have h : (C.atSlot i).m=valueAt C.dims i := by simp [Cert.atSlot,hi]
  have h' : (C.atSlot i).k=costAt C.dims C.src C.code C.offset i := by simp [Cert.atSlot,hi]
  have hh := ih i (show i<C.total by unfold Cert.total; omega) (h ▸ hm)
  rwa [h,h'] at hh

lemma sparse_below {Reachable : ℕ → ℕ → Prop} {C : Cert} {M i : ℕ}
    (ih : Below Reachable C M) (hi : i<C.nSparse) (hm : (C.sparse i).m<M) :
    ¬ Reachable (C.sparse i).m (C.sparse i).k := by
  have he : C.N+i-C.N=i := by omega
  have hneg : ¬ C.N+i<C.N := by omega
  have h : (C.atSlot (C.N+i)).m=(C.sparse i).m := by simp [Cert.atSlot,hneg,he]
  have h' : (C.atSlot (C.N+i)).k=(C.sparse i).k := by simp [Cert.atSlot,hneg,he]
  have hh := ih (C.N+i) (show C.N+i<C.total by unfold Cert.total; omega) (h ▸ hm)
  rwa [h,h'] at hh

lemma lookup_below {Reachable : ℕ → ℕ → Prop} {C : Cert} {M m k : ℕ}
    (mono : ∀ {m a b}, Reachable m a → a≤b → Reachable m b)
    (ih : Below Reachable C M) (hm : m<M)
    (hc : lookupCheck C.nSparse C.sparse C.hashes m k=true) :
    ¬ Reachable m k := by
  obtain ⟨i,hi,_,he,hk⟩ := lookupCheck_sound hc
  intro hr
  exact sparse_below ih hi (he ▸ hm) (he ▸ mono hr hk)

/-- The exact multiplication branch uses the dense family without any
per-divisor lookup or enumeration. -/
lemma family_mul {Reachable : ℕ → ℕ → Prop} {C : Cert} {i k x y a b w f : ℕ}
    (mono : ∀ {m a b}, Reachable m a → a≤b → Reachable m b)
    (ih : Below Reachable C (valueAt C.dims i))
    (hd : Valid C.dims) (hi : i<C.N)
    (hx : 1<x) (hy : 1<y) (hxx : x<valueAt C.dims i) (hyy : y<valueAt C.dims i)
    (hm : x*y=valueAt C.dims i) (hrx : Reachable x a) (hry : Reachable y b)
    (hn : C.N≤2^f) (hcode : C.code<2^((C.src+1)*C.N))
    (hwidth : C.src+2≤w)
    (hk : k-1+2*C.offset-weight C.dims (decode (box C.dims) i)≤2^w)
    (hc : wordCheck w C.N
        (convertWord C.src w false f C.N C.code)
        (convertWord C.src w true f C.N C.code)
        (alphaRank (box (atIndex C.dims i))) (k-1+2*C.offset-weight C.dims (decode (box C.dims) i))
        (mask w (box (atIndex C.dims i)))=true) : k<a+b := by
  obtain ⟨u,v,hu,hv,hux,hvy,hcost⟩ := atIndex_factor_bound hd hi hx hy hm hn hcode hwidth hk hc
  have hb₁ := family_below ih hu (hux ▸ hxx)
  have hb₂ := family_below ih hv (hvy ▸ hyy)
  have hp : costAt C.dims C.src C.code C.offset u<a := by
    by_contra! hh
    exact hb₁ (mono (hux ▸ hrx) hh)
  have hq : costAt C.dims C.src C.code C.offset v<b := by
    by_contra! hh
    exact hb₂ (mono (hvy ▸ hry) hh)
  omega

#print axioms family_mul
#print axioms lookup_below
end UnifiedCertificate
namespace UnifiedRows
open Mathoverflow75792 OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1

-- E and the positive-index values of G follow the bounds of the parent reduction by @zxcipo753
-- https://github.com/lefttosolve2/open-math-agents/pull/282398.
-- After removing factors of three the residual cost may be zero, with cofactor one.
def E (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then 1 else if k % 3 = 0 then 3 ^ (k / 3)
  else if k % 3 = 1 then 4 * 3 ^ (k / 3 - 1) else 2 * 3 ^ (k / 3)

def G (k : ℕ) : ℕ :=
  if k ≤ 6 then
    match k with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 4 | 5 => 5 | _ => 8
  else
    max (if k % 2 = 0 then 2 ^ (k / 2) else 0)
      (if k % 3 = 0 then 2 * 3 ^ (k / 3 - 1) + 2
       else if k % 3 = 1 then 3 ^ (k / 3) + 1
       else 4 * 3 ^ (k / 3 - 1) + 4)

-- The forward differences of the Selfridge bound are nondecreasing.
private lemma slopeE (k : ℕ) (h : k ≤ 127) :
    E (k+1) + E (k+1) ≤ E k + E (k+2) := by
  have aux : ∀ j : Fin 128, E (j.val+1) + E (j.val+1) ≤ E j.val + E (j.val+2) := by
    decide
  exact aux ⟨k, by omega⟩

private lemma pushE (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 128) :
    E (a+1) + E b ≤ E a + E (b+1) := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b h ih =>
    have hs := slopeE b (by omega)
    specialize ih (by omega)
    change E (a+1) + E (b+1) ≤ E a + E (b+2)
    omega

private lemma sumE (c a b : ℕ) (ha : c ≤ a) (hb : a ≤ b) (h : a + b ≤ 129) :
    E a + E b ≤ E c + E (a+b-c) := by
  induction a, ha using Nat.le_induction generalizing b with
  | base => rw [Nat.add_sub_cancel_left]
  | succ a hca ih =>
    have hx := pushE a b (by omega) (by omega)
    have hy := ih (b+1) (by omega) (by omega)
    rw [show a.succ + b - c = a + (b+1) - c by omega]
    exact hx.trans hy

private lemma pairE (c a b : ℕ) (ha : c ≤ a) (hb : c ≤ b) (h : a+b ≤ 129) :
    E a + E b ≤ E c + E (a+b-c) := by
  rcases le_total a b with hle|hle
  · exact sumE c a b ha hle h
  · rw [add_comm (E a), add_comm a]
    exact sumE c b a hb hle (by omega)

lemma fourSum (a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) (h : a+b ≤ 129) :
    E a + E b ≤ 4 + E (a+b-4) :=
  pairE 4 a b ha hb h

set_option maxHeartbeats 3000000 in
private lemma multG : ∀ a b : Fin 130, a.val + b.val ≤ 129 →
    G a.val * G b.val ≤ G (a.val + b.val) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma sumG : ∀ k : Fin 130, ∀ t : Fin 45,
    3^t.val ≤ 1 + E (k.val-1) →
    3*t.val ≤ k.val ∧
    ((1 + E (k.val-1)) / 3^t.val ≤ G (k.val-3*t.val) ∨ (k.val = 3 ∧ t.val = 0)) := by
  decide +kernel

private lemma valuationLE {i j x y : ℕ} (he : 3^i * x = 3^j * y) (hx : ¬ 3 ∣ x) : j ≤ i := by
  by_contra! h
  have hd : 3^i * 3 ∣ 3^i * x := by
    rw [he, ← pow_succ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 h) y
  exact hx ((Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3^i)).mp hd)

private lemma addG {k t u : ℕ} (hk : k ≤ 129) (hs : 3^t*u ≤ 1 + E (k-1)) (hu : ¬ 3 ∣ u) :
    3*t ≤ k ∧ u ≤ G (k-3*t) := by
  have ht : 3^t ≤ 1 + E (k-1) :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < u)).trans hs
  have h30 : t < 45 := by
    have hmax : ∀ i : Fin 130, 1 + E (i.val-1) < 3^45 := by decide
    exact Nat.lt_of_not_ge fun hn =>
      (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 3) hn).trans ht))
        (hmax ⟨k, by omega⟩)
  have h := sumG ⟨k, by omega⟩ ⟨t, h30⟩ ht
  change 3*t ≤ k ∧ ((1 + E (k-1)) / 3^t ≤ G (k-3*t) ∨ (k = 3 ∧ t = 0)) at h
  refine ⟨h.1, ?_⟩
  rcases h.2 with h'|⟨rfl,rfl⟩
  · exact le_trans ((Nat.le_div_iff_mul_le (by positivity : 0 < 3^t)).2
      (by rwa [Nat.mul_comm])) h'
  · change 1*u ≤ 1+2 at hs
    change u ≤ 2
    omega

lemma gBound {m k t u : ℕ} (hr : Reachable m k) (hk : k ≤ 129)
    (he : m = 3^t*u) (hu : ¬ 3 ∣ u) : 3*t ≤ k ∧ u ≤ G (k-3*t) := by
  induction hr generalizing t u with
  | one =>
    apply addG hk _ hu
    rw [← he]
    decide
  | @add x y a b hx hy _ _ =>
    apply addG hk _ hu
    rw [← he]
    exact le_trans (Nat.add_le_add (reachable_le_E hx) (reachable_le_E hy))
      (pairE 1 a b (reachable_pos_snd hx) (reachable_pos_snd hy) hk)
  | @mul x y a b hx hy ihx ihy =>
    have hx0 : x ≠ 0 := by obtain ⟨_, _, h, _⟩ := hx.dec; omega
    have hy0 : y ≠ 0 := by obtain ⟨_, _, h, _⟩ := hy.dec; omega
    obtain ⟨i,v,hv,hx'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx0 3 (by decide)
    obtain ⟨j,w,hw,hy'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hy0 3 (by decide)
    obtain ⟨hi,hv'⟩ := ihx (by omega) hx' hv
    obtain ⟨hj,hw'⟩ := ihy (by omega) hy' hw
    have hp : 3^t * u = 3^(i+j)*(v*w) := by
      rw [← he, hx', hy', pow_add, mul_mul_mul_comm]
    have hvw : ¬ 3 ∣ v*w := fun hd =>
      ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hd).elim hv hw
    have htt : t = i+j := le_antisymm (valuationLE hp.symm hvw) (valuationLE hp hu)
    rw [htt] at hp
    have huu := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^(i+j)) hp
    refine ⟨by omega, ?_⟩
    rw [huu, show a+b-3*t = (a-3*i)+(b-3*j) by omega]
    exact (Nat.mul_le_mul hv' hw').trans (multG ⟨a-3*i, by omega⟩
      ⟨b-3*j, by omega⟩ (by dsimp; omega))

private def trialBlock (p : ℕ) : ℕ → ℕ → Bool
  | 0, a => p % a != 0
  | k + 1, a => trialBlock p k a && trialBlock p k (a + 2^k)

private theorem trialBlock_sound {p : ℕ} (k a : ℕ)
    (h : trialBlock p k a = true) (m : ℕ) (lo : a ≤ m) (hi : m < a + 2^k) :
    ¬ m ∣ p := by
  induction k generalizing a with
  | zero =>
    have hm : m = a := by simp only [pow_zero] at hi; omega
    subst m
    simpa only [trialBlock, bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero] using h
  | succ k ih =>
    rw [trialBlock, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases hm : m < a + 2^k
    · exact ih a h.1 lo hm
    · exact ih (a + 2^k) h.2 (by omega) (by omega)

private theorem trialPrime (p k : ℕ) (hp : 2 ≤ p) (hs : p < (2 + 2^k)^2)
    (h : trialBlock p k 2 = true) : Nat.Prime p := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, fun m lo hi =>
    trialBlock_sound k 2 h m lo (lt_of_le_of_lt hi ?_)⟩
  exact Nat.sqrt_lt.mpr (by simpa only [pow_two] using hs)

/-
A finite certificate for the remaining near-extremal values.
A row (m,k) rules out an expression for m with k or fewer ones. The certificate
is checked by strong induction on m, so rows may point to each other only at
strictly smaller arguments. Trial division is unnecessary: a factored product
covers all possible last multiplications, and the additive estimate leaves
only summands of cost one, two, or three.
-/

def strip3 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, m => if m % 3 = 0 then 1 + strip3 fuel (m/3) else 0

def v (m : ℕ) : ℕ := strip3 128 m

def cheapG (m k : ℕ) : Bool :=
  decide (E k < m) ||
  let t := v m
  let u := m / 3^t
  (u % 3 != 0 && m == 3^t * u && (decide (k < 3*t) || decide (G (k-3*t) < u)))

lemma cheapG_sound {m k : ℕ} (hk : k ≤ 129) (hc : cheapG m k = true) : ¬ Reachable m k := by
  intro hr
  simp only [cheapG, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    beq_iff_eq] at hc
  rcases hc with h | ⟨⟨hu,he⟩,hlt⟩
  · exact (not_lt_of_ge (show m ≤ E k from reachable_le_E hr)) h
  · obtain ⟨h₁,h₂⟩ := gBound hr hk he (mt Nat.dvd_iff_mod_eq_zero.mp hu)
    exact hlt.elim (not_lt_of_ge h₁) (not_lt_of_ge h₂)

end UnifiedRows
namespace UnifiedRows
open Mathoverflow75792 OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1
open UnifiedCertificate FamilyMask FamilyFactor FamilyCompact FamilyShape FamilyWord AuthoritativeLookup
abbrev CheapSound (cheap : ℕ → ℕ → Bool) := ∀ {m k}, k≤129 → cheap m k=true → ¬ Reachable m k

def blocked (C : Cert) (cheap : ℕ → ℕ → Bool) (m k : ℕ) : Bool :=
  cheap m k || lookupCheck C.nSparse C.sparse C.hashes m k
lemma blocked_sound {C : Cert} {cheap : ℕ → ℕ → Bool} (hcSound : CheapSound cheap)
    {M m k n : ℕ} (ih : Below Reachable C M)
    (hm : m<M) (hk : k≤129) (hc : blocked C cheap m k=true) (hr : Reachable m n) : k<n := by
  by_contra! h
  simp only [blocked,Bool.or_eq_true] at hc
  rcases hc with hc|hc
  · exact hcSound hk hc (hr.le h)
  · exact lookup_below (fun h hh => h.le hh) ih hm hc (hr.le h)

structure Row where
  m : ℕ
  k : ℕ
  fs : List (ℕ×ℕ)
  c : ℕ
  addCode : ℕ
  code : ℕ
  fi : Option ℕ

abbrev Factors := List (ℕ × ℕ)

def factorValue : Factors → ℕ
  | [] => 1
  | (p,e) :: tail => p ^ e * factorValue tail

def divs : Factors → List ℕ
  | [] => [1]
  | (p,e) :: tail => (List.range (e+1)).flatMap fun i =>
        (divs tail).map (fun x => p ^ i * x)

lemma mem_divs {L : Factors} (h : ∀ f ∈ L, Nat.Prime f.1) {x : ℕ}
    (hx : x ∣ factorValue L) : x ∈ divs L := by
  induction L generalizing x with
  | nil =>
    rw [factorValue, Nat.dvd_one] at hx
    simp [divs, hx]
  | cons f tail ih =>
    rcases f with ⟨p,e⟩
    rw [factorValue] at hx
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hx
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (h (p,e) (by simp))).mp ha
    rw [divs]
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b,ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hb,rfl⟩⟩


/-- Base-1000 digits give a proposed threshold for the smaller factor.
Each is checked on both sides of the split. -/
def splits (C : Cert) (cheap : ℕ → ℕ → Bool) (m k : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, z =>
    let y := m / x
    if 1 < x ∧ x ≤ y then
      let a := z % 1000
      decide (a < k) && blocked C cheap x a && blocked C cheap y (k-a-1) &&
        splits C cheap m k xs (z / 1000)
    else splits C cheap m k xs z

lemma splits_sound {C : Cert} {cheap : ℕ → ℕ → Bool} (hcSound : CheapSound cheap) {m k : ℕ} (ih : Below Reachable C m)
    (hk : k ≤ 129) (xs : List ℕ) (z : ℕ) (hs : splits C cheap m k xs z = true)
    {x y a b : ℕ} (hmem : x ∈ xs) (hx : x < m) (hy : y < m) (hle : x ≤ y)
    (hmul : x * y = m) (hr : Reachable x a) (hr' : Reachable y b) :
    k < a + b := by
  induction xs generalizing z with
  | nil => simp at hmem
  | cons d ds step =>
    rw [splits] at hs
    rcases List.mem_cons.mp hmem with he | hmem
    · subst d
      have h1 : 1 < x := by
        by_contra! hn
        have hxy := Nat.mul_le_mul_right y hn
        rw [one_mul] at hxy
        omega
      have hd : m / x = y := by rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
      change (if 1 < x ∧ x ≤ m / x then _ else _) = _ at hs
      rw [if_pos (show 1 < x ∧ x ≤ m / x by rw [hd]; exact ⟨h1,hle⟩)] at hs
      simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨hzk,hx₀⟩,hy₀⟩,_⟩ := hs
      have ha := blocked_sound hcSound ih hx (by omega) hx₀ hr
      have hb := blocked_sound hcSound ih hy (by omega) hy₀ hr'
      omega
    · dsimp only at hs
      split at hs
      · rw [Bool.and_eq_true] at hs
        exact step _ hs.2 hmem
      · exact step _ hs hmem


/-- Check all possible additive small-summand values with one cost threshold per value. -/
def sumSplits (C : Cert) (cheap : ℕ → ℕ → Bool) (m k : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, z =>
    if 0 < x ∧ x < m then
      let a := z % 1000
      decide (a < k) && blocked C cheap x a && blocked C cheap (m-x) (k-a-1) &&
        sumSplits C cheap m k xs (z / 1000)
    else sumSplits C cheap m k xs z

lemma sumSplits_sound {C : Cert} {cheap : ℕ → ℕ → Bool} (hcSound : CheapSound cheap) {m k : ℕ} (ih : Below Reachable C m)
    (hk : k ≤ 129) (xs : List ℕ) (z : ℕ) (hs : sumSplits C cheap m k xs z = true)
    {x y a b : ℕ} (hm : x ∈ xs) (hx : x < m) (hy : y < m)
    (hadd : x+y=m) (hr : Reachable x a) (hr' : Reachable y b) : k < a+b := by
  induction xs generalizing z with
  | nil => simp at hm
  | cons d ds step =>
    rw [sumSplits] at hs
    rcases List.mem_cons.mp hm with he | hm
    · subst d
      have hpos : 0 < x := by
        obtain ⟨_, _, hv, _⟩ := hr.dec
        omega
      have hd : m-x=y := by omega
      rw [if_pos ⟨hpos,hx⟩] at hs
      simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨hzk,hx₀⟩,hy₀⟩,_⟩ := hs
      have ha := blocked_sound hcSound ih hx (by omega) hx₀ hr
      have hb := blocked_sound hcSound ih hy (by omega) hy₀ hr'
      omega
    · dsimp only at hs
      split at hs
      · rw [Bool.and_eq_true] at hs
        exact step _ hs.2 hm
      · exact step _ hs hm

lemma E_mono_small {a b : ℕ} (h : a ≤ b) (hb : b ≤ 129) : E a ≤ E b := by
  have h' : ∀ i j : Fin 130, i.val ≤ j.val → E i.val ≤ E j.val := by
    decide +kernel
  exact h' ⟨a,by omega⟩ ⟨b,by omega⟩ h


def familyCheck (C : Cert) (F R : ℕ) (r : Row) (i : ℕ) : Bool :=
  decide (i<C.N) && (valueAt C.dims i == r.m) &&
  decide (r.k-1+2*C.offset-weight C.dims (decode (box C.dims) i)≤16) &&
  wordCheck 4 C.N F R
    (alphaRank (box (atIndex C.dims i))) (r.k-1+2*C.offset-weight C.dims (decode (box C.dims) i))
    (mask 4 (box (atIndex C.dims i)))

def checkMult (C : Cert) (cheap : ℕ → ℕ → Bool) (primes : List ℕ) (F R : ℕ) (r : Row) : Bool :=
  match r.fi with
  | some i => familyCheck C F R r i
  | none => r.fs.all (fun f => primes.contains f.1) && (r.m == factorValue r.fs) &&
      splits C cheap r.m r.k (divs r.fs) r.code

lemma checkMult_sound {C : Cert} {cheap : ℕ → ℕ → Bool} (hcSound : CheapSound cheap)
    {primes : List ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    {F R : ℕ} {r : Row} (ih : Below Reachable C r.m)
    (hDims : Valid C.dims) (hSrc : C.src+2≤4) (hN : C.N≤2^15)
    (hCode : C.code<2^((C.src+1)*C.N))
    (hF : F=convertWord C.src 4 false 15 C.N C.code) (hR : R=convertWord C.src 4 true 15 C.N C.code)
    (hk : r.k≤129) (hc : checkMult C cheap primes F R r=true)
    {x y a b : ℕ} (hx : x<r.m) (hy : y<r.m) (hm : x*y=r.m)
    (hrx : Reachable x a) (hry : Reachable y b) : r.k<a+b := by
  unfold checkMult at hc
  split at hc
  · rename_i i hi
    simp only [familyCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    obtain ⟨⟨⟨hidx,hval⟩,hthreshold⟩,hpacked⟩ := hc
    have hx1 : 1<x := by
      by_contra! h
      have hh := Nat.mul_le_mul_right y h
      rw [one_mul,hm] at hh
      omega
    have hy1 : 1<y := by
      by_contra! h
      have hh := Nat.mul_le_mul_left x h
      rw [mul_one,hm] at hh
      omega
    rw [←hval] at ih hx hy hm
    exact family_mul (fun h hh => h.le hh) ih hDims hidx hx1 hy1 hx hy hm hrx hry hN hCode hSrc hthreshold (by rwa [←hF,←hR])
  · simp only [Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨⟨hf,he⟩,hs⟩ := hc
    have hpr : ∀ f ∈ r.fs, Nat.Prime f.1 :=
      fun f h => hp _ (List.contains_iff_mem.mp (List.all_eq_true.mp hf f h))
    rcases le_total x y with hle|hle
    · have hmem : x ∈ divs r.fs := mem_divs hpr ⟨y,he.symm.trans hm.symm⟩
      exact splits_sound hcSound ih hk _ _ hs hmem hx hy hle hm hrx hry
    · have hm' := (Nat.mul_comm _ _).trans hm
      have hmem : y ∈ divs r.fs := mem_divs hpr ⟨x,he.symm.trans hm'.symm⟩
      have := splits_sound hcSound ih hk _ _ hs hmem hy hx hle hm' hry hrx
      omega

def checkRow (C : Cert) (cheap : ℕ → ℕ → Bool) (primes : List ℕ) (F R : ℕ) (r : Row) : Bool :=
  decide (2≤r.m) && decide (r.k≤129) && decide (2≤r.c) && decide (2*r.c≤r.k) &&
  decide (E r.c+E (r.k-r.c)<r.m) &&
  sumSplits C cheap r.m r.k (List.range (E (r.c-1)+1)) r.addCode &&
  checkMult C cheap primes F R r

lemma row_sound {C : Cert} {cheap : ℕ → ℕ → Bool} (hcSound : CheapSound cheap)
    {primes : List ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    {F R : ℕ} (r : Row) (ih : Below Reachable C r.m)
    (hDims : Valid C.dims) (hSrc : C.src+2≤4) (hN : C.N≤2^15)
    (hCode : C.code<2^((C.src+1)*C.N))
    (hF : F=convertWord C.src 4 false 15 C.N C.code) (hR : R=convertWord C.src 4 true 15 C.N C.code)
    (hc : checkRow C cheap primes F R r=true) : ¬ Reachable r.m r.k := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hm,hk⟩,hc2⟩,hck⟩,hcut⟩,haddCheck⟩,hs⟩ := hc
  intro hr
  obtain ⟨x,hx,y,hy,a,ha,b,hb,hab,hrx,hry,h⟩ :=
    (reachable_iff_of_two_le _ _ hm).mp hr
  rcases h with hadd | hmul
  · by_cases hac : a < r.c
    · have hxE : x ≤ E a := reachable_le_E hrx
      have hxB : x ≤ E (r.c-1) := hxE.trans (E_mono_small (by omega) (by omega))
      have hmem : x ∈ List.range (E (r.c-1)+1) := List.mem_range.mpr (by omega)
      have := sumSplits_sound hcSound ih hk _ _ haddCheck hmem hx hy hadd hrx hry
      omega
    by_cases hbc : b < r.c
    · have hyE : y ≤ E b := reachable_le_E hry
      have hyB : y ≤ E (r.c-1) := hyE.trans (E_mono_small (by omega) (by omega))
      have hmem : y ∈ List.range (E (r.c-1)+1) := List.mem_range.mpr (by omega)
      have := sumSplits_sound hcSound ih hk _ _ haddCheck hmem hy hx ((Nat.add_comm _ _).trans hadd) hry hrx
      omega
    have hsum := pairE r.c a b (by omega) (by omega) (by omega)
    rw [hab] at hsum
    have hxe : x ≤ E a := reachable_le_E hrx
    have hye : y ≤ E b := reachable_le_E hry
    omega
  · have hh := checkMult_sound hcSound hp ih hDims hSrc hN hCode hF hR hk hs hx hy hmul hrx hry
    omega
#print axioms row_sound
end UnifiedRows
namespace UnifiedRows
open Mathoverflow75792 UnifiedCertificate FamilyMask FamilyFactor FamilyCompact FamilyWord AuthoritativeLookup

/-- Every occupied sparse slot carries the authoritative row's key and budget. -/
def sparseValid (C : Cert) (cheap : ℕ → ℕ → Bool) (primes : List ℕ) (F R : ℕ)
    (rowAt : ℕ → Row) (j : ℕ) : Bool :=
  let r := rowAt j
  (r.m == (C.sparse j).m) && (r.k == (C.sparse j).k) &&
    (if r.m=0 then true else checkRow C cheap primes F R r)

/-- One validation per dense slot. A slot may refer to an exact sparse row,
or be proved directly by the universal cheap bound. -/
def familyValid (C : Cert) (cheap : ℕ → ℕ → Bool) (i : ℕ) : Bool :=
  let m:=valueAt C.dims i
  let k:=costAt C.dims C.src C.code C.offset i
  decide (k≤129) && blocked C cheap m k

theorem all_valid {C : Cert} {cheap : ℕ → ℕ → Bool} (hcSound : CheapSound cheap)
    {primes : List ℕ} (hp : ∀ p∈primes,Nat.Prime p) {F R : ℕ} {rowAt : ℕ → Row}
    (hd : Valid C.dims) (hs : C.src+2≤4) (hn : C.N≤2^15)
    (hw : C.code<2^((C.src+1)*C.N))
    (hF : F=convertWord C.src 4 false 15 C.N C.code)
    (hR : R=convertWord C.src 4 true 15 C.N C.code)
    (hSparse : ∀ j<C.nSparse,sparseValid C cheap primes F R rowAt j=true)
    (hFamily : ∀ i<C.N,familyValid C cheap i=true) :
    ∀ j<C.total, ¬ Reachable (C.atSlot j).m (C.atSlot j).k := by
  apply GlobalCertificate.all_of_local
  intro j hj ih
  by_cases hcase : j<C.N
  · have hf := hFamily j hcase
    simp only [familyValid,Bool.and_eq_true,decide_eq_true_eq,blocked,Bool.or_eq_true] at hf
    obtain ⟨hk,hf⟩ := hf
    have hval : (C.atSlot j).m=valueAt C.dims j := by simp [Cert.atSlot,hcase]
    have hcost : (C.atSlot j).k=costAt C.dims C.src C.code C.offset j := by simp [Cert.atSlot,hcase]
    rw [hval,hcost]
    rw [hval] at ih
    rcases hf with hc|hc
    · exact hcSound hk hc
    · obtain ⟨i,hi,hpos,he,hk'⟩ := lookupCheck_sound hc
      have hv := hSparse i hi
      simp only [sparseValid,Bool.and_eq_true,beq_iff_eq] at hv
      obtain ⟨⟨hm,hkc⟩,hh⟩ := hv
      have hrpos : (rowAt i).m≠0 := by omega
      rw [if_neg hrpos] at hh
      have he' : (rowAt i).m=valueAt C.dims j := hm.trans he
      have hi' : Below Reachable C (rowAt i).m := by rwa [he']
      have hh' := row_sound hcSound hp (rowAt i) hi' hd hs hn hw hF hR hh
      rw [he',hkc] at hh'
      intro hr
      exact hh' (hr.le hk')
  · have hi : j-C.N<C.nSparse := by unfold Cert.total at hj; omega
    have hv := hSparse (j-C.N) hi
    simp only [sparseValid,Bool.and_eq_true,beq_iff_eq] at hv
    obtain ⟨⟨he,hk⟩,hh⟩ := hv
    have hval : (C.atSlot j).m=(rowAt (j-C.N)).m := by simp [Cert.atSlot,hcase,he]
    have hcost : (C.atSlot j).k=(rowAt (j-C.N)).k := by simp [Cert.atSlot,hcase,hk]
    rw [hval,hcost]
    rw [hval] at ih
    split at hh
    · rename_i hzero
      rw [hzero]
      exact not_reachable_zero_fst _
    · exact row_sound hcSound hp _ ih hd hs hn hw hF hR hh
#print axioms all_valid
end UnifiedRows
namespace FastDecode
open FamilyMask FamilyFactor FamilyCompact
/-- Carry the current mixed-radix extent through the recursion. -/
def decodeFast : Box → ℕ → ℕ → List ℕ
  | [],_,_ => []
  | (r,_)::bs,n,i =>
    let q:=n/r
    i/q :: decodeFast bs q (i%q)

theorem decodeFast_eq (bs : Box) (i : ℕ) (hr : ∀ b∈bs,0<b.1) :
    decodeFast bs (extent bs) i=decode bs i := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨r,a⟩
    have hp := hr (r,a) (by simp)
    have ht : ∀ b∈bs,0<b.1 := fun b hb => hr b (by simp [hb])
    simp only [extent,decodeFast,decode]
    rw [Nat.mul_div_cancel_left _ hp,ih _ ht]

/-- Jointly compute value and additive weight from one pass. -/
def evalDigits : List Dim → List ℕ → ℕ × ℕ
  | d::ds,b::bs =>
    let z:=evalDigits ds bs
    (d.p^b*z.1,d.w*b+z.2)
  | _,_ => (1,0)
lemma evalDigits_eq (ds : List Dim) (bs : List ℕ) :
    evalDigits ds bs=(value ds bs,weight ds bs) := by
  induction ds generalizing bs with
  | nil => rfl
  | cons d ds ih => cases bs <;> simp [evalDigits,value,weight,ih]
def evalAt (ds : List Dim) (i : ℕ) : ℕ × ℕ :=
  evalDigits ds (decodeFast (box ds) (extent (box ds)) i)
theorem evalAt_eq {ds : List Dim} (h : Valid ds) (i : ℕ) :
    evalAt ds i=(valueAt ds i,weight ds (decode (box ds) i)) := by
  have hr : ∀ b∈box ds,0<b.1 := by
    intro b hb
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (h d hd).2
  simp [evalAt,decodeFast_eq _ _ hr,evalDigits_eq,valueAt]
#print axioms evalAt_eq
end FastDecode
namespace UnifiedRows
open FamilyMask FamilyFactor FamilyCompact FastDecode UnifiedCertificate
def digitFast (src code i : ℕ) : ℕ := (code >>> ((src+1)*i)) % 2^(src+1)
lemma digitFast_eq (src code i : ℕ) : digitFast src code i=digit src code i := by
  simp [digitFast,digit,Nat.shiftRight_eq_div_pow]

def familyValidFast (C : Cert) (cheap : ℕ → ℕ → Bool) (i : ℕ) : Bool :=
  let z := evalAt C.dims i
  let k := z.2 + digitFast C.src C.code i - C.offset
  decide (k≤129) && blocked C cheap z.1 k

lemma familyValidFast_eq (C : Cert) (cheap : ℕ → ℕ → Bool) (i : ℕ) (hd : Valid C.dims) :
    familyValidFast C cheap i=familyValid C cheap i := by
  unfold familyValidFast familyValid
  rw [evalAt_eq hd,digitFast_eq]
  rfl
#print axioms familyValidFast_eq
end UnifiedRows
