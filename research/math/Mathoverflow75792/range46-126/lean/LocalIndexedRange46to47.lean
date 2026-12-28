import Mathlib.Tactic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Sqrt

set_option profiler true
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
-- New generalized certificate for exponents 46..47.

/-!
The Selfridge bound is discretely convex. For a number of complexity at most 93,
removing each factor of three saves three units in the bound for its cofactor.
-/

namespace FastPrime

def fp {p : ℕ} (a : ZMod p) : ℕ → ℕ → ZMod p
  | 0, _ => 1
  | f+1, e =>
    let r := fp a f (e/2)
    if e % 2 = 0 then r*r else r*r*a

theorem fp_correct {p : ℕ} (a : ZMod p) (f e : ℕ) (he : e < 2^f) : fp a f e = a^e := by
  induction f generalizing e with
  | zero =>
    have h : e = 0 := by simp at he; omega
    subst e
    simp [fp]
  | succ f ih =>
    rw [pow_succ] at he
    have hd : e/2 < 2^f := by omega
    rw [fp, ih (e/2) hd]
    by_cases h : e % 2 = 0
    · rw [if_pos h, ← pow_add]
      congr 1
      omega
    · rw [if_neg h, ← pow_add, ← pow_succ]
      congr 1
      omega

/-- Kernel-verifiable Lucas certificate using structural binary powering. -/
theorem lucas_fast (p a f : ℕ) (ps : List ℕ)
    (hsize : p-1 < 2^f) (hprod : ps.prod = p-1)
    (hprime : ∀ q ∈ ps, Nat.Prime q)
    (hpow : fp (a : ZMod p) f (p-1) = 1)
    (hnot : ps.all (fun q => decide (fp (a : ZMod p) f ((p-1)/q) ≠ 1)) = true) : Nat.Prime p := by
  apply lucas_primality p (a : ZMod p)
  · exact (fp_correct _ _ _ hsize).symm.trans hpow
  · intro q hq hqd
    have hm : q ∈ ps := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun r hr => Nat.prime_iff.mp (hprime r hr)) (hprod.symm ▸ hqd)
    have hn := List.all_eq_true.mp hnot q hm
    have hsub : (p-1)/q < 2^f := (Nat.div_le_self _ _).trans_lt hsize
    rwa [decide_eq_true_eq, fp_correct _ _ _ hsub] at hn
end FastPrime
namespace FastPrime
structure PCert where
  p : ℕ
  a : ℕ
  f : ℕ
  ps : List ℕ

def checkP (known : List ℕ) (r : PCert) : Bool :=
  decide (r.p-1 < 2^r.f) && (r.ps.prod == r.p-1) &&
  r.ps.all (fun q => known.contains q) &&
  decide (fp (r.a : ZMod r.p) r.f (r.p-1) = 1) &&
  r.ps.all (fun q => decide (fp (r.a : ZMod r.p) r.f ((r.p-1)/q) ≠ 1))

def checkPs : List ℕ → List PCert → Bool
  | _, [] => true
  | known, r :: rs => checkP known r && checkPs (r.p::known) rs

lemma checkP_sound {known : List ℕ} (hp : ∀ q ∈ known, Nat.Prime q) {r : PCert}
    (hc : checkP known r = true) : Nat.Prime r.p := by
  simp only [checkP, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hs,hprod⟩,hknown⟩,hpow⟩,hnot⟩ := hc
  exact lucas_fast r.p r.a r.f r.ps hs hprod
    (fun q hq => hp q (List.contains_iff_mem.mp (List.all_eq_true.mp hknown q hq))) hpow hnot

lemma checkPs_sound {known : List ℕ} {rs : List PCert}
    (hp : ∀ q ∈ known, Nat.Prime q) (hc : checkPs known rs = true) :
    ∀ q ∈ rs.map PCert.p, Nat.Prime q := by
  induction rs generalizing known with
  | nil => simp
  | cons r rs ih =>
    rw [checkPs, Bool.and_eq_true] at hc
    have hr := checkP_sound hp hc.1
    intro q hq
    rw [List.map_cons, List.mem_cons] at hq
    rcases hq with hq|hq
    · simpa [hq] using hr
    · apply ih (known:=r.p::known) _ hc.2 q hq
      intro s hs
      rcases List.mem_cons.mp hs with hs|hs
      · simpa [hs] using hr
      · exact hp s hs
end FastPrime

namespace PowerTwoRange46to47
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
private lemma slopeE (k : ℕ) (h : k ≤ 91) :
    E (k+1) + E (k+1) ≤ E k + E (k+2) := by
  have aux : ∀ j : Fin 92, E (j.val+1) + E (j.val+1) ≤ E j.val + E (j.val+2) := by
    decide
  exact aux ⟨k, by omega⟩

private lemma pushE (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 92) :
    E (a+1) + E b ≤ E a + E (b+1) := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b h ih =>
    have hs := slopeE b (by omega)
    specialize ih (by omega)
    change E (a+1) + E (b+1) ≤ E a + E (b+2)
    omega

private lemma sumE (c a b : ℕ) (ha : c ≤ a) (hb : a ≤ b) (h : a + b ≤ 93) :
    E a + E b ≤ E c + E (a+b-c) := by
  induction a, ha using Nat.le_induction generalizing b with
  | base => rw [Nat.add_sub_cancel_left]
  | succ a hca ih =>
    have hx := pushE a b (by omega) (by omega)
    have hy := ih (b+1) (by omega) (by omega)
    rw [show a.succ + b - c = a + (b+1) - c by omega]
    exact hx.trans hy

private lemma pairE (c a b : ℕ) (ha : c ≤ a) (hb : c ≤ b) (h : a+b ≤ 93) :
    E a + E b ≤ E c + E (a+b-c) := by
  rcases le_total a b with hle|hle
  · exact sumE c a b ha hle h
  · rw [add_comm (E a), add_comm a]
    exact sumE c b a hb hle (by omega)

lemma fourSum (a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) (h : a+b ≤ 93) :
    E a + E b ≤ 4 + E (a+b-4) :=
  pairE 4 a b ha hb h

set_option maxHeartbeats 3000000 in
private lemma multG : ∀ a b : Fin 94, a.val + b.val ≤ 93 →
    G a.val * G b.val ≤ G (a.val + b.val) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma sumG : ∀ k : Fin 94, ∀ t : Fin 33,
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

private lemma addG {k t u : ℕ} (hk : k ≤ 93) (hs : 3^t*u ≤ 1 + E (k-1)) (hu : ¬ 3 ∣ u) :
    3*t ≤ k ∧ u ≤ G (k-3*t) := by
  have ht : 3^t ≤ 1 + E (k-1) :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < u)).trans hs
  have h30 : t < 33 := by
    have hmax : ∀ i : Fin 94, 1 + E (i.val-1) < 3^33 := by decide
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

lemma gBound {m k t u : ℕ} (hr : Reachable m k) (hk : k ≤ 93)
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

def cheap (m k : ℕ) : Bool :=
  decide (E k < m) ||
  let t := v m
  let u := m / 3^t
  (u % 3 != 0 && m == 3^t * u && (decide (k < 3*t) || decide (G (k-3*t) < u)))

lemma cheap_sound {m k : ℕ} (hk : k ≤ 93) (hc : cheap m k = true) : ¬ Reachable m k := by
  intro hr
  simp only [cheap, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    beq_iff_eq] at hc
  rcases hc with h | ⟨⟨hu,he⟩,hlt⟩
  · exact (not_lt_of_ge (show m ≤ E k from reachable_le_E hr)) h
  · obtain ⟨h₁,h₂⟩ := gBound hr hk he (mt Nat.dvd_iff_mod_eq_zero.mp hu)
    exact hlt.elim (not_lt_of_ge h₁) (not_lt_of_ge h₂)

abbrev Factors := List (ℕ × ℕ)

def value : Factors → ℕ
  | [] => 1
  | (p,e) :: tail => p ^ e * value tail

def divs : Factors → List ℕ
  | [] => [1]
  | (p,e) :: tail => (List.range (e+1)).flatMap fun i =>
        (divs tail).map (fun x => p ^ i * x)

lemma mem_divs {L : Factors} (h : ∀ f ∈ L, Nat.Prime f.1) {x : ℕ}
    (hx : x ∣ value L) : x ∈ divs L := by
  induction L generalizing x with
  | nil =>
    rw [value, Nat.dvd_one] at hx
    simp [divs, hx]
  | cons f tail ih =>
    rcases f with ⟨p,e⟩
    rw [value] at hx
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hx
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (h (p,e) (by simp))).mp ha
    rw [divs]
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b,ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hb,rfl⟩⟩

structure Row where
  m : ℕ
  k : ℕ
  fs : Factors
  c : ℕ
  addCode : ℕ
  code : ℕ
  dep : List ℕ

def blocked (L : List Row) (m k : ℕ) : Bool :=
  cheap m k || L.any (fun r => r.m == m && decide (k ≤ r.k))

def Below (L : List Row) (M : ℕ) : Prop :=
  ∀ r ∈ L, r.m < M → ¬ Reachable r.m r.k

lemma blocked_sound {L : List Row} {M m k n : ℕ} (ih : Below L M)
    (hm : m < M) (hk : k ≤ 93) (hc : blocked L m k = true)
    (hr : Reachable m n) : k < n := by
  by_contra! h
  simp only [blocked, Bool.or_eq_true] at hc
  rcases hc with hcheap | hw
  · exact cheap_sound hk hcheap (hr.le h)
  obtain ⟨r,hmem,hh⟩ := List.any_eq_true.mp hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
  obtain ⟨he,hle⟩ := hh
  subst m
  exact ih r hmem hm (hr.le (h.trans hle))

/-- Base-1000 digits give a proposed threshold for the smaller factor.
Each is checked on both sides of the split. -/
def splits (L : List Row) (m k : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, z =>
    let y := m / x
    if 1 < x ∧ x ≤ y then
      let a := z % 1000
      decide (a < k) && blocked L x a && blocked L y (k-a-1) &&
        splits L m k xs (z / 1000)
    else splits L m k xs z

lemma splits_sound {L : List Row} {m k : ℕ} (ih : Below L m)
    (hk : k ≤ 93) (xs : List ℕ) (z : ℕ) (hs : splits L m k xs z = true)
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
      have ha := blocked_sound ih hx (by omega) hx₀ hr
      have hb := blocked_sound ih hy (by omega) hy₀ hr'
      omega
    · dsimp only at hs
      split at hs
      · rw [Bool.and_eq_true] at hs
        exact step _ hs.2 hmem
      · exact step _ hs hmem


/-- Check all possible additive small-summand values with one cost threshold per value. -/
def sumSplits (L : List Row) (m k : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, z =>
    if 0 < x ∧ x < m then
      let a := z % 1000
      decide (a < k) && blocked L x a && blocked L (m-x) (k-a-1) &&
        sumSplits L m k xs (z / 1000)
    else sumSplits L m k xs z

lemma sumSplits_sound {L : List Row} {m k : ℕ} (ih : Below L m)
    (hk : k ≤ 93) (xs : List ℕ) (z : ℕ) (hs : sumSplits L m k xs z = true)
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
      have ha := blocked_sound ih hx (by omega) hx₀ hr
      have hb := blocked_sound ih hy (by omega) hy₀ hr'
      omega
    · dsimp only at hs
      split at hs
      · rw [Bool.and_eq_true] at hs
        exact step _ hs.2 hm
      · exact step _ hs hm

lemma E_mono_small {a b : ℕ} (h : a ≤ b) (hb : b ≤ 93) : E a ≤ E b := by
  have h' : ∀ i j : Fin 94, i.val ≤ j.val → E i.val ≤ E j.val := by
    decide +kernel
  exact h' ⟨a,by omega⟩ ⟨b,by omega⟩ h

def localRows (L : Array Row) (r : Row) : List Row :=
  r.dep.filterMap (fun i => L[i]?)

lemma localRows_subset {L : Array Row} {r q : Row} (h : q ∈ localRows L r) : q ∈ L.toList := by
  obtain ⟨i,_,he⟩ := List.mem_filterMap.mp h
  exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? he)

def checkRow (primes : List ℕ) (L : Array Row) (r : Row) : Bool :=
  decide (2 ≤ r.m) && decide (r.k ≤ 93) && decide (2 ≤ r.c) &&
  decide (2*r.c ≤ r.k) && decide (E r.c + E (r.k-r.c) < r.m) &&
  r.fs.all (fun f => primes.contains f.1) && (r.m == value r.fs) &&
  sumSplits (localRows L r) r.m r.k (List.range (E (r.c-1)+1)) r.addCode &&
  splits (localRows L r) r.m r.k (divs r.fs) r.code

lemma row_sound {primes : List ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    {L : Array Row} (r : Row) (ihGlobal : Below L.toList r.m)
    (hc : checkRow primes L r = true) : ¬ Reachable r.m r.k := by
  have ih : Below (localRows L r) r.m := fun q hm hlt => ihGlobal q (localRows_subset hm) hlt
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm,hk⟩,hc2⟩,hck⟩,hcut⟩,hf⟩,he⟩,haddCheck⟩,hs⟩ := hc
  have hpr : ∀ f ∈ r.fs, Nat.Prime f.1 :=
    fun f h => hp _ (List.contains_iff_mem.mp (List.all_eq_true.mp hf f h))
  intro hr
  obtain ⟨x,hx,y,hy,a,ha,b,hb,hab,hrx,hry,h⟩ :=
    (reachable_iff_of_two_le _ _ hm).mp hr
  rcases h with hadd | hmul
  · by_cases hac : a < r.c
    · have hxE : x ≤ E a := reachable_le_E hrx
      have hxB : x ≤ E (r.c-1) := hxE.trans (E_mono_small (by omega) (by omega))
      have hmem : x ∈ List.range (E (r.c-1)+1) := List.mem_range.mpr (by omega)
      have := sumSplits_sound ih hk _ _ haddCheck hmem hx hy hadd hrx hry
      omega
    by_cases hbc : b < r.c
    · have hyE : y ≤ E b := reachable_le_E hry
      have hyB : y ≤ E (r.c-1) := hyE.trans (E_mono_small (by omega) (by omega))
      have hmem : y ∈ List.range (E (r.c-1)+1) := List.mem_range.mpr (by omega)
      have := sumSplits_sound ih hk _ _ haddCheck hmem hy hx ((Nat.add_comm _ _).trans hadd) hry hrx
      omega
    have hsum := pairE r.c a b (by omega) (by omega) (by omega)
    rw [hab] at hsum
    have hxe : x ≤ E a := reachable_le_E hrx
    have hye : y ≤ E b := reachable_le_E hry
    omega
  · rcases le_total x y with hle | hle
    · have hmem : x ∈ divs r.fs := mem_divs hpr ⟨y,he.symm.trans hmul.symm⟩
      have := splits_sound ih hk _ _ hs hmem hx hy hle hmul hrx hry
      omega
    · have hmul' := (Nat.mul_comm _ _).trans hmul
      have hmem : y ∈ divs r.fs := mem_divs hpr ⟨x,he.symm.trans hmul'.symm⟩
      have := splits_sound ih hk _ _ hs hmem hy hx hle hmul' hry hrx
      omega
lemma rows_sound {primes : List ℕ} (hp : ∀ p ∈ primes, Nat.Prime p)
    {L : Array Row} (hc : L.toList.all (checkRow primes L) = true) (M : ℕ) :
    Below L.toList M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro r h hr
    exact row_sound hp r (ih _ hr) (List.all_eq_true.mp hc r h)


def pData : List FastPrime.PCert := [
  ⟨3,2,2,[2]⟩,
  ⟨5,2,3,[2, 2]⟩,
  ⟨7,3,3,[2, 3]⟩,
  ⟨11,2,4,[2, 5]⟩,
  ⟨13,2,4,[2, 2, 3]⟩,
  ⟨17,3,5,[2, 2, 2, 2]⟩,
  ⟨19,2,5,[2, 3, 3]⟩,
  ⟨23,5,5,[2, 11]⟩,
  ⟨29,2,5,[2, 2, 7]⟩,
  ⟨31,3,5,[2, 3, 5]⟩,
  ⟨37,2,6,[2, 2, 3, 3]⟩,
  ⟨41,6,6,[2, 2, 2, 5]⟩,
  ⟨43,3,6,[2, 3, 7]⟩,
  ⟨47,5,6,[2, 23]⟩,
  ⟨53,2,6,[2, 2, 13]⟩,
  ⟨59,2,6,[2, 29]⟩,
  ⟨71,7,7,[2, 5, 7]⟩,
  ⟨73,5,7,[2, 2, 2, 3, 3]⟩,
  ⟨79,3,7,[2, 3, 13]⟩,
  ⟨83,2,7,[2, 41]⟩,
  ⟨89,3,7,[2, 2, 2, 11]⟩,
  ⟨97,5,7,[2, 2, 2, 2, 2, 3]⟩,
  ⟨109,6,7,[2, 2, 3, 3, 3]⟩,
  ⟨113,3,7,[2, 2, 2, 2, 7]⟩,
  ⟨127,3,7,[2, 3, 3, 7]⟩,
  ⟨151,6,8,[2, 3, 5, 5]⟩,
  ⟨163,2,8,[2, 3, 3, 3, 3]⟩,
  ⟨167,5,8,[2, 83]⟩,
  ⟨173,2,8,[2, 2, 43]⟩,
  ⟨223,3,8,[2, 3, 37]⟩,
  ⟨233,3,8,[2, 2, 2, 29]⟩,
  ⟨257,3,9,[2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨293,2,9,[2, 2, 73]⟩,
  ⟨331,3,9,[2, 3, 5, 11]⟩,
  ⟨337,10,9,[2, 2, 2, 2, 3, 7]⟩,
  ⟨389,2,9,[2, 2, 97]⟩,
  ⟨397,5,9,[2, 2, 3, 3, 11]⟩,
  ⟨431,7,9,[2, 5, 43]⟩,
  ⟨439,15,9,[2, 3, 73]⟩,
  ⟨467,2,9,[2, 233]⟩,
  ⟨569,3,10,[2, 2, 2, 71]⟩,
  ⟨631,3,10,[2, 3, 3, 5, 7]⟩,
  ⟨683,5,10,[2, 11, 31]⟩,
  ⟨1039,3,11,[2, 3, 173]⟩,
  ⟨2113,5,12,[2, 2, 2, 2, 2, 2, 3, 11]⟩,
  ⟨2333,2,12,[2, 2, 11, 53]⟩,
  ⟨2351,13,12,[2, 5, 5, 47]⟩,
  ⟨2713,5,12,[2, 2, 2, 3, 113]⟩,
  ⟨4153,5,13,[2, 2, 2, 3, 173]⟩,
  ⟨4513,7,13,[2, 2, 2, 2, 2, 3, 47]⟩,
  ⟨5419,3,13,[2, 3, 3, 7, 43]⟩,
  ⟨8191,17,13,[2, 3, 3, 5, 7, 13]⟩,
  ⟨8501,7,14,[2, 2, 5, 5, 5, 17]⟩,
  ⟨9719,17,14,[2, 43, 113]⟩,
  ⟨13367,5,14,[2, 41, 163]⟩,
  ⟨23311,3,15,[2, 3, 3, 5, 7, 37]⟩,
  ⟨43691,6,16,[2, 5, 17, 257]⟩,
  ⟨61681,29,16,[2, 2, 2, 2, 3, 5, 257]⟩,
  ⟨65537,3,17,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨121369,7,17,[2, 2, 2, 3, 13, 389]⟩,
  ⟨122921,3,17,[2, 2, 2, 5, 7, 439]⟩,
  ⟨131071,3,17,[2, 3, 5, 17, 257]⟩,
  ⟨174763,17,18,[2, 3, 3, 7, 19, 73]⟩,
  ⟨178481,3,18,[2, 2, 2, 2, 5, 23, 97]⟩,
  ⟨524287,3,19,[2, 3, 3, 3, 7, 19, 73]⟩,
  ⟨599479,6,20,[2, 3, 11, 31, 293]⟩,
  ⟨2099863,3,22,[2, 3, 3, 43, 2713]⟩,
  ⟨2796203,5,22,[2, 23, 89, 683]⟩,
  ⟨13264529,3,24,[2, 2, 2, 2, 31, 47, 569]⟩,
  ⟨164511353,3,28,[2, 2, 2, 41, 59, 8501]⟩,
  ⟨174401083,3,28,[2, 3, 3, 2333, 4153]⟩,
  ⟨616318177,5,30,[2, 2, 2, 2, 2, 3, 37, 167, 1039]⟩,
  ⟨2147483647,7,31,[2, 3, 3, 7, 11, 31, 151, 331]⟩]
def ps : List ℕ := 2 :: pData.map FastPrime.PCert.p
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma primeData_checked : FastPrime.checkPs [2] pData = true := by decide +kernel
lemma primes_sound : ∀ q ∈ ps, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with h|h
  · subst q; exact Nat.prime_two
  · exact FastPrime.checkPs_sound (known:=[2]) (rs:=pData)
      (fun z hz => by simp at hz; subst z; exact Nat.prime_two) primeData_checked q h

def table : Array Row := #[
  ⟨23,10,[(23, 1)],2,0,0,[]⟩,
  ⟨31,10,[(31, 1)],2,0,0,[]⟩,
  ⟨47,12,[(47, 1)],2,0,0,[]⟩,
  ⟨69,13,[(3, 1), (23, 1)],2,0,2,[0]⟩,
  ⟨79,13,[(79, 1)],2,0,0,[]⟩,
  ⟨93,13,[(3, 1), (31, 1)],2,0,2,[1]⟩,
  ⟨115,14,[(5, 1), (23, 1)],2,0,4,[]⟩,
  ⟨127,14,[(127, 1)],2,0,0,[]⟩,
  ⟨141,15,[(3, 1), (47, 1)],2,0,2,[2]⟩,
  ⟨151,15,[(151, 1)],2,0,0,[]⟩,
  ⟨345,17,[(3, 1), (5, 1), (23, 1)],2,0,7002004,[6]⟩,
  ⟨381,17,[(3, 1), (127, 1)],2,0,2,[7]⟩,
  ⟨431,18,[(431, 1)],2,0,0,[]⟩,
  ⟨445,18,[(5, 1), (89, 1)],2,0,4,[]⟩,
  ⟨511,18,[(7, 1), (73, 1)],2,0,5,[]⟩,
  ⟨631,19,[(631, 1)],2,0,0,[]⟩,
  ⟨683,19,[(683, 1)],2,0,0,[]⟩,
  ⟨1143,20,[(3, 2), (127, 1)],2,0,5002,[7, 11]⟩,
  ⟨1335,21,[(3, 1), (5, 1), (89, 1)],2,0,7002004,[13]⟩,
  ⟨1985,22,[(5, 1), (397, 1)],2,0,4,[]⟩,
  ⟨2047,22,[(23, 1), (89, 1)],2,0,8,[]⟩,
  ⟨2049,22,[(3, 1), (683, 1)],2,0,2,[16]⟩,
  ⟨2107,22,[(7, 2), (43, 1)],2,0,5010,[]⟩,
  ⟨2113,22,[(2113, 1)],2,0,0,[]⟩,
  ⟨2351,23,[(2351, 1)],2,0,0,[]⟩,
  ⟨4513,25,[(4513, 1)],2,0,0,[]⟩,
  ⟨5955,25,[(3, 1), (5, 1), (397, 1)],2,0,7002004,[19]⟩,
  ⟨6141,25,[(3, 1), (23, 1), (89, 1)],2,0,11002008,[20]⟩,
  ⟨6223,25,[(7, 2), (127, 1)],2,0,11005,[]⟩,
  ⟨6321,25,[(3, 1), (7, 2), (43, 1)],2,0,8002010005010,[22]⟩,
  ⟨6339,25,[(3, 1), (2113, 1)],2,0,2,[23]⟩,
  ⟨8525,26,[(5, 2), (11, 1), (31, 1)],2,0,8011004006009,[]⟩,
  ⟨11023,27,[(73, 1), (151, 1)],2,0,12,[]⟩,
  ⟨15709,28,[(23, 1), (683, 1)],2,0,9,[]⟩,
  ⟨15841,28,[(7, 1), (31, 1), (73, 1)],2,0,5010012,[1]⟩,
  ⟨18669,28,[(3, 1), (7, 2), (127, 1)],2,0,8002011005013,[28]⟩,
  ⟨18963,28,[(3, 2), (7, 2), (43, 1)],2,0,11005008013002010005010,[22, 29]⟩,
  ⟨19561,28,[(31, 1), (631, 1)],2,0,9,[]⟩,
  ⟨23311,29,[(23311, 1)],2,0,0,[]⟩,
  ⟨25575,29,[(3, 1), (5, 2), (11, 1), (31, 1)],2,0,11007009012002008011014004006009,[31]⟩,
  ⟨32767,30,[(7, 1), (31, 1), (151, 1)],2,0,5009014,[]⟩,
  ⟨35333,30,[(89, 1), (397, 1)],2,0,12,[]⟩,
  ⟨37933,30,[(7, 1), (5419, 1)],2,0,5,[]⟩,
  ⟨38227,30,[(7, 1), (43, 1), (127, 1)],2,0,5010013,[]⟩,
  ⟨38335,30,[(5, 1), (11, 1), (17, 1), (41, 1)],2,0,11012004014006007010,[]⟩,
  ⟨45655,31,[(5, 1), (23, 1), (397, 1)],2,0,13004009,[]⟩,
  ⟨46063,31,[(73, 1), (631, 1)],2,0,12,[]⟩,
  ⟨47127,31,[(3, 1), (23, 1), (683, 1)],2,0,12002009,[33]⟩,
  ⟨48599,31,[(23, 1), (2113, 1)],2,0,9,[]⟩,
  ⟨56007,31,[(3, 2), (7, 2), (127, 1)],2,0,11005014008002011005013,[28, 35]⟩,
  ⟨77161,32,[(7, 1), (73, 1), (151, 1)],2,0,5011014,[]⟩,
  ⟨78545,32,[(5, 1), (23, 1), (683, 1)],2,0,13004008,[]⟩,
  ⟨95281,33,[(151, 1), (631, 1)],2,0,14,[]⟩,
  ⟨105999,33,[(3, 1), (89, 1), (397, 1)],2,0,15002012,[41]⟩,
  ⟨113799,33,[(3, 1), (7, 1), (5419, 1)],2,0,8002005,[42]⟩,
  ⟨114681,33,[(3, 1), (7, 1), (43, 1), (127, 1)],2,0,8013002016005010013,[43]⟩,
  ⟨115005,33,[(3, 1), (5, 1), (11, 1), (17, 1), (41, 1)],2,0,14015007009010013002011012014004014006007010,[44]⟩,
  ⟨136927,34,[(7, 1), (31, 1), (631, 1)],2,0,15005009,[37]⟩,
  ⟨136965,34,[(3, 1), (5, 1), (23, 1), (397, 1)],2,0,16007012002013004009,[45]⟩,
  ⟨145797,34,[(3, 1), (23, 1), (2113, 1)],2,0,12002009,[48]⟩,
  ⟨163177,34,[(7, 1), (23311, 1)],2,0,5,[]⟩,
  ⟨174763,34,[(174763, 1)],2,0,0,[]⟩,
  ⟨176665,34,[(5, 1), (89, 1), (397, 1)],2,0,4012016,[]⟩,
  ⟨233017,35,[(43, 1), (5419, 1)],2,0,10,[]⟩,
  ⟨235635,35,[(3, 1), (5, 1), (23, 1), (683, 1)],2,0,16007011002013004008,[51]⟩,
  ⟨322441,36,[(7, 1), (73, 1), (631, 1)],2,0,17005011,[]⟩,
  ⟨341397,36,[(3, 2), (7, 1), (5419, 1)],2,0,11005008002005,[42, 54]⟩,
  ⟨341713,36,[(31, 1), (73, 1), (151, 1)],2,0,9011013,[]⟩,
  ⟨344043,36,[(3, 2), (7, 1), (43, 1), (127, 1)],2,0,11016005008013016002016005010013,[43, 55]⟩,
  ⟨349525,36,[(5, 2), (11, 1), (31, 1), (41, 1)],2,0,15008011013014004015016006009010,[]⟩,
  ⟨524287,37,[(524287, 1)],2,0,0,[]⟩,
  ⟨524288,37,[(2, 19)],2,0,17015013011009007005003001,[]⟩,
  ⟨529995,37,[(3, 1), (5, 1), (89, 1), (397, 1)],2,0,7015002016004012016,[62]⟩,
  ⟨666967,38,[(7, 1), (151, 1), (631, 1)],2,0,5013017,[]⟩,
  ⟨699051,38,[(3, 1), (43, 1), (5419, 1)],2,0,13002010,[63]⟩,
  ⟨940285,39,[(5, 1), (89, 1), (2113, 1)],2,0,17004012,[]⟩,
  ⟨1048576,39,[(2, 20)],2,0,19017015013011009007005003001,[71]⟩,
  ⟨1048577,39,[(17, 1), (61681, 1)],2,0,7,[]⟩,
  ⟨1355755,40,[(5, 1), (397, 1), (683, 1)],2,0,4016018,[]⟩,
  ⟨1398101,40,[(23, 1), (89, 1), (683, 1)],2,0,8012018,[]⟩,
  ⟨1427953,40,[(31, 1), (73, 1), (631, 1)],2,0,9012017,[]⟩,
  ⟨1443179,40,[(683, 1), (2113, 1)],2,0,18,[]⟩,
  ⟨2097151,41,[(7, 2), (127, 1), (337, 1)],2,0,10018005013016,[]⟩,
  ⟨2097152,41,[(2, 21)],2,0,19017015013011009007005003001,[71, 76]⟩,
  ⟨2099863,41,[(2099863, 1)],2,0,0,[]⟩,
  ⟨2796203,42,[(2796203, 1)],2,0,0,[]⟩,
  ⟨2820855,42,[(3, 1), (5, 1), (89, 1), (2113, 1)],2,0,20007015002017004012,[75]⟩,
  ⟨2953711,42,[(31, 1), (151, 1), (631, 1)],2,0,9014017,[]⟩,
  ⟨4063295,43,[(5, 1), (23, 1), (89, 1), (397, 1)],2,0,13016021004009012016,[]⟩,
  ⟨4194304,43,[(2, 22)],2,0,21019017015013011009007005003001,[71, 76, 83]⟩,
  ⟨4194305,43,[(5, 1), (397, 1), (2113, 1)],2,0,21004016,[]⟩,
  ⟨4325311,43,[(23, 1), (89, 1), (2113, 1)],2,0,21008012,[]⟩,
  ⟨8388607,45,[(47, 1), (178481, 1)],2,0,10,[]⟩,
  ⟨8388608,45,[(2, 23)],2,0,21019017015013011009007005003001,[71, 76, 83, 89]⟩,
  ⟨13264529,46,[(13264529, 1)],2,0,0,[]⟩,
  ⟨16777216,47,[(2, 24)],2,0,23021019017015013011009007005003001,[71, 76, 83, 89, 93]⟩,
  ⟨33554432,49,[(2, 25)],2,0,23021019017015013011009007005003001,[71, 76, 83, 89, 93, 95]⟩,
  ⟨67108864,51,[(2, 26)],2,0,25023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96]⟩,
  ⟨119304647,52,[(7, 1), (11, 1), (31, 1), (151, 1), (331, 1)],2,0,21012014019021005016020022006023025009013015,[]⟩,
  ⟨134217728,53,[(2, 27)],2,0,25023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97]⟩,
  ⟨268435456,55,[(2, 28)],2,0,27025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99]⟩,
  ⟨357913941,55,[(3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)],2,0,24015017022024008019023025009026012016018002021025012014019021005016020022006023025009013015,[98]⟩,
  ⟨363595115,55,[(5, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,19021023024011022024025012025014016017004024026015016018019007018019021007021022009024011012,[]⟩,
  ⟨509033161,56,[(7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,20022024025012023025026013026015017018005025026015017018019007017019020008021022010024011013,[]⟩,
  ⟨536870912,57,[(2, 29)],2,0,27025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100]⟩,
  ⟨1073741823,58,[(3, 2), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)],2,0,27018020025027011022026012015019021005024015017022024008019023025009026028012016018002021025027012028014019021005016020022006023025009013015,[98, 101]⟩,
  ⟨1073741824,59,[(2, 30)],3,1000,29027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 105]⟩,
  ⟨1090785345,58,[(3, 1), (5, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,22024026027014025027028015017019020007027018019021022010021022024010024025012027014015002019021023024011022024025012025027014016017004024026027015016018019007018019021007021022009024011012,[102]⟩,
  ⟨1431655765,59,[(5, 1), (17, 1), (257, 1), (65537, 1)],2,0,27012019004023008015,[]⟩,
  ⟨1527099483,59,[(3, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,23025027028015026028016018020021008028018020021022010020022023011024025013027014016002020022024025012023025026013026028015017018005025026028015028017018019007017019020008021022010024011013,[103]⟩,
  ⟨2147483647,60,[(2147483647, 1)],2,0,0,[]⟩,
  ⟨2147483648,61,[(2, 31)],3,1000,29027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 110]⟩,
  ⟨2545165805,61,[(5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,25027029030017028030018020022023010030020022023024012022024025013026027015029016018004021022024025013024025027013027028015017018005025027028015029017019020007018020021008022023010025012013,[102, 103]⟩,
  ⟨3272356035,61,[(3, 2), (5, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,25027029017028018020022023010021022024025013024025027013027028015017018005022024026027014025027028015028017019020007027029018019021022010021022024010024025012027014015002029019021023024011022024025012025027014028016017004024026027015028029016018019007029018019021007021022009024011012,[102, 107]⟩,
  ⟨4294967295,62,[(3, 1), (5, 1), (17, 1), (257, 1), (65537, 1)],2,0,30015022007026011018002027012019004023008015,[108]⟩,
  ⟨4294967296,63,[(2, 32)],3,1000,31029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 114]⟩,
  ⟨4581298449,62,[(3, 2), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,26028030018029019021023024011021023024025013023025026014027028016017019005023025027028015026028029016029018020021008028029018020021022010020022023011024025013027014016002030020022024025012023025026013026028015029017018005025026028015028029017018019007029017019020008021022010024011013,[103, 109]⟩,
  ⟨5726623061,63,[(131071, 1), (43691, 1)],2,0,29,[]⟩,
  ⟨6663706835,63,[(5, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],2,0,21022012024014014004027017018007019009010030,[]⟩,
  ⟨7635497415,64,[(3, 1), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,28030020031021023025026013023025026027015025027028016029030018019021007024025027028016027028030016030031018020021008028030031018020022023010021023024011025026013028015016002025027029030017028030031018020022023010030020022023024012022024025013026027015029016018004030021022024025013024025027013027028015030017018005025027028015029030017019020007030031018020021008022023010025012013,[102, 103, 107, 109, 112]⟩,
  ⟨8589934591,64,[(7, 1), (23, 1), (89, 1), (599479, 1)],2,0,26014018005021009012,[]⟩,
  ⟨8589934592,65,[(2, 33)],3,1000,31029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 120]⟩,
  ⟨9817068105,64,[(3, 3), (5, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,28030020031021023025026013024025027028016027028030016030018020021008025027029030017028030031018020022023010030021022024025013024025027013027028015030017018005022024026027014025027028015028030017019020007027029030018019021022010021022024010024025012027014015002029031019021023024011022024025012025027014028016017004024026027015028029016018019007029030018019021007021022009024011012,[102, 107, 113]⟩,
  ⟨9972894583,64,[(43, 1), (127, 1), (337, 1), (5419, 1)],2,0,23026010029013015023,[]⟩,
  ⟨10180663220,64,[(2, 2), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,28030020031021023025026013023025026027015025027028016029030018019021008024025027028016027028030016030018020021009028030018020022023010021023024011025026013028015016003026028030031018029031019021023024011031021023024025013024025027014027028016030018019006022024025027014025027028015028029016018019007026028029016030018020021008019021022009023024011026013014001024026028029016027029030017031019021022009029031019021022024011022024025012025027014028016017004030020022024025012023025026013026027015029016018005024026027015028029016018019006029030017019020007021022009024011012,[]⟩,
  ⟨13743895347,65,[(3, 3), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,29031021022024026027014024026027028016026028029017030031019020022008026028030031018029031019021023024011031021023024025013023025026014027028016030017019005023025027028015026028029016029031018020021008028029031018031020021022010020022023011024025013027014016002030020022024025012023025026013026028015029017018005025026028015028029017031018019007029030017019020008021022010024011013,[103, 109, 116]⟩,
  ⟨17179869183,66,[(3, 1), (131071, 1), (43691, 1)],2,0,2032029,[117]⟩,
  ⟨17179869184,67,[(2, 34)],3,1000,33031029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 121, 126]⟩,
  ⟨19991120505,66,[(3, 1), (5, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],2,0,24025015027017017007030020021010022012013002031021022012024014014004027017018007019009010030,[118]⟩,
  ⟨22906492245,67,[(3, 2), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,31023024026028029016026028029030018028030031019032021022024010027028030031019030031033019021023024011031021023025026013024026027014028029016031018019005028030032033020031033021023025026013033023025026027015025027028016029030018032019021007024025027028016027028030016030031018020021008028030031018032020022023010021023024011025026013028015016002025027029030017028030031018031033020022023010030031033020022023024012022024025013026027015029016018004030032021022024025013024025027013027028015030017018005025027028015029030017032019020007030031018033020021008022023010025012013,[102, 103, 107, 109, 112, 113, 116, 119]⟩,
  ⟨29918683749,67,[(3, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,26029013032016018026002023026010029013015023,[123]⟩,
  ⟨30541989660,67,[(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,31023024026028029016026028029030018028030031019032021022024011027028030031019030031033019021023024012031021023025026013024026027014028029016031018019006028030032020031021023025026013023025026027015025027028016029030018032019021008024025027028016027028030016030031018020021009028030031018032020022023010021023024011025026013028015016003029031021032022024026027014024026027028016027028030017030031019021022009025027028030017028030031018031032019021022010029031032019021023024011022024025012026027014029016017004026028030031018029031032019021023024011031021023024025013024025027014027028016030018019006031022024025027014025027028015028029016031018019007026028029016030031018020021008031032019021022009023024011026013014001027029031032019030032020022024025012032022024025027014025027028015028030017031019020007023025027028015026028029016029030018032019021008027029030018031032019021022009032020022023010024025012027014015002024026028029016027029030017031032019021022009029031032019021022024011022024025012025027014028016017004030031020022024025012023025026013026027015029016018005024026027015028029016031018019006029030017032019020007021022009024011012,[124]⟩,
  ⟨34359738367,68,[(31, 1), (71, 1), (127, 1), (122921, 1)],2,0,21023010025012013032,[1]⟩,
  ⟨34359738368,69,[(2, 35)],3,1000,33031029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 121, 127, 132]⟩,
  ⟨68719476735,70,[(3, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,34026027029031032019029031032033021031033022024025027013030031033022033034022024026027014034024026028029016027029030017031032019034021022008031033023034024026028029016026028029030018028030031019032033021022024010027028030031019030031033019033034021023024011031033034021023025026013024026027014028029016031018019005028030032033020031033034021023025026013033023025026027015025027028016029030018032019021007033024025027028016027028030016030031018033020021008028030031018032033020022023010033034021023024011025026013028015016002025027029030017028030031018031033020022023010030031033020033022023024012034022024025013026027015029016018004030032033021034022024025013024025027013027028015030017018005025027028015029030017032019020007030031018033020021008022023010025012013,[102, 103, 107, 109, 112, 113, 116, 119, 122, 125, 129]⟩,
  ⟨68719476736,71,[(2, 36)],3,1000,35033031029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 121, 127, 133, 134]⟩,
  ⟨69810262081,70,[(7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,29032016019021029005024026034010029013016024,[123]⟩,
  ⟨73300775185,70,[(5, 1), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],2,0,28029019031021021011032022022012024014015004034024025014026016017007027017018008019009010030,[]⟩,
  ⟨78536544841,70,[(79, 1), (8191, 1), (121369, 1)],2,0,12024032,[]⟩,
  ⟨81445305761,70,[(467, 1), (174401083, 1)],2,0,16,[]⟩,
  ⟨89756051247,70,[(3, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,29032016019021029005026029013032016018026002023026033010029013015023,[123, 130]⟩,
  ⟨91625968980,70,[(2, 2), (3, 2), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)],2,0,26027029031032019029031032033021031033022024025027014030031033022033022024026027015024026028029016027029030017031032019034021022009031033023034024026028029016026028029030018028030031019032033021022024011027028030031019030031033019033021023024012031033021023025026013024026027014028029016031018019006028030032033020031033034021023025026013033023025026027015025027028016029030018032019021008033024025027028016027028030016030031018033020021009028030031018032033020022023010033021023024011025026013028015016003032024025027029030017027029030031019030031033020033022024025012028030031033020031033034021022024025013032022024026027014025027028015029030017032019020007029031033034021032034022024026027014034024026027028016027028030017030031019033021022009025027028030017028030031018031032019021022010029031032019033021023024011022024025012026027014029016017004026028030031018029031032019033034021023024011031033034021023024025013024025027014027028016030018019006031033022024025027014025027028015028029016031018019007026028029016030031018033020021008031032019034021022009023024011026013014001030032034022033023025027028015025027028030017028030031018031033020022023010026028030031018029031032019032033021022024011030032033021022024025012023025026013027028015030017018005027029031032019030032033020034022024025012032034022024025027014025027028015028030017031019020007033023025027028015026028029016029030018032019021008027029030018031032019021022009032033020022023010024025012027014015002024026028029016027029030017031032019034021022009029031032019033034021022024011033022024025012025027014028016017004030031033020033022024025012023025026013026027015029016018005024026027015028029016031018019006029030017032019020007034021022009024011012,[124, 131]⟩,
  ⟨91625968981,71,[(174763, 1), (524287, 1)],3,1000,34,[61, 141]⟩,
  ⟨137438953471,72,[(223, 1), (616318177, 1)],2,0,15,[]⟩,
  ⟨137438953472,73,[(2, 37)],3,1000,35033031029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 121, 127, 133, 135, 143]⟩,
  ⟨162139963543,72,[(73, 1), (151, 1), (631, 1), (23311, 1)],2,0,25029012031014018027,[]⟩,
  ⟨162890611522,72,[(2, 1), (467, 1), (174401083, 1)],2,0,18001017,[139]⟩,
  ⟨183251937962,72,[(2, 1), (174763, 1), (524287, 1)],2,0,35001033,[142]⟩,
  ⟨209430786243,73,[(3, 1), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,32035019022024032008027029013032016019027002029032016035019021029005024026034010029013016024,[123, 130, 136]⟩,
  ⟨219902325555,73,[(3, 1), (5, 1), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],2,0,31032022034024024014035025025015027017018007027028017029019020010030020021011022012013033002028029019031021021011032022022012024014015034004034024025014026016017007027017018008019009010030,[137]⟩,
  ⟨244335917283,73,[(3, 1), (467, 1), (174401083, 1)],2,0,19002016,[139]⟩,
  ⟨274877906942,73,[(2, 1), (223, 1), (616318177, 1)],2,0,16001014,[]⟩,
  ⟨274877906943,74,[(3, 1), (174763, 1), (524287, 1)],3,1000,2034037,[61, 70, 142, 151]⟩,
  ⟨274877906944,75,[(2, 38)],4,2001000,37035033031029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 121, 127, 133, 135, 144, 151, 152]⟩,
  ⟨279241048324,73,[(2, 2), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,32035019022024032009027029013032016019027003030033017020022030007025027035012030015017025001028031015034018021028005023025033010028013015023,[]⟩,
  ⟨366503875924,74,[(2, 2), (174763, 1), (524287, 1)],2,0,3035001033036,[142, 147]⟩,
  ⟨366503875925,75,[(5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],3,1000,33034024036026026016037027027017029019020009029030019031021022011032022023013024014015035004035024025015027017017007028018018008020010011031,[1, 31, 44, 69, 118, 137, 155]⟩,
  ⟨481977699847,75,[(7, 1), (31, 1), (151, 1), (631, 1), (23311, 1)],2,0,28032015036019023033005023027009031014018027,[]⟩,
  ⟨488671834566,75,[(2, 1), (3, 1), (467, 1), (174401083, 1)],2,0,21004018001020002017,[139, 146, 150]⟩,
  ⟨488671834567,76,[(7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],3,1000,35022025027035011030032016035019022030005024027035011030037014017024,[7, 22, 28, 42, 43, 63, 123, 136, 158]⟩,
  ⟨549755813886,75,[(2, 1), (3, 1), (174763, 1), (524287, 1)],2,0,4035001036002033036,[142, 147, 152]⟩,
  ⟨549755813887,76,[(7, 1), (79, 1), (8191, 1), (121369, 1)],3,1000,18030005037013025033,[4, 138, 160]⟩,
  ⟨549755813888,77,[(2, 39)],4,2001000,37035033031029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 121, 127, 133, 135, 144, 153, 160, 161]⟩,
  ⟨558482096648,75,[(2, 3), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,34021024026034011029031015034018021029005032035019022024032009027029014032017019027003030033017036020023030007025027035012030015017025001028031015034018021028005023026033010029036013015023,[154]⟩,
  ⟨628292358729,76,[(3, 2), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,35022025027035011030032016035019022030005032035019022024032008027029037013032016019027002029032016035019021029005024026034010029037013016024,[123, 130, 136, 140, 148]⟩,
  ⟨733007751850,76,[(2, 1), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],2,0,34035025037027027017028028018030020021010030031020032022023013033023024014025015016036006036025026016028018018008029019019009021011012032001032033023035025025015036026027016028018019009028029018030020021011031021022012024013014034004034024024014026016016036006027017018007019009010030,[156]⟩,
  ⟨837723144972,76,[(2, 2), (3, 1), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,35022025027035012030032016035019022030006032035019022024032009027029013032016019027003033036020023025033010028030015033018020028004030033017036020022030007025027035012030015017025001031034018037021024031008026028036013031016018026002028031015034018021028005023025033010028036013015023,[154]⟩,
  ⟨977343669134,77,[(2, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,36023026028036013031033017036020023031007025028036012031015018025001034037021024026034011029031016034019021029005023026034010029037013016023,[159]⟩,
  ⟨1099511627774,77,[(2, 1), (7, 1), (79, 1), (8191, 1), (121369, 1)],2,0,19031007014026034001017029037005036012024032,[161]⟩,
  ⟨1099511627775,78,[(3, 1), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],3,1000,36037027038029029019030030020032022023012032033022034024025014035025026016027017018038007038027028018030020020010031021021011023013014034002033034024036026026016037027027017029019020009029030019031021022011032022023013024014015035004035024025015027017017037007028018018008020010011031,[1, 5, 31, 39, 44, 56, 69, 77, 118, 128, 137, 149, 156, 168]⟩,
  ⟨1099511627776,79,[(2, 40)],4,2001000,39037035033031029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 121, 127, 133, 135, 144, 153, 162, 168, 169]⟩,
  ⟨1172812402961,78,[(23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],2,0,38021026027030009029030034013035038017018021,[]⟩,
  ⟨1466015503700,78,[(2, 2), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],2,0,36037027029029019030030020032022023012032033022034024025015035025026016027017018008038027028018030020020010031021021011023013014034003034035025037027027017038028029018030020021011030031020032022023013033023024014026015016036006036026026016028018018008029019020009021011012032001032033023035025025015036026027017028018019009038028029018030020021011032021022012024014014035004034024024014026016017036006027017018038008020009010030,[156, 165]⟩,
  ⟨1466015503701,79,[(3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],3,1000,38025028030038014033035019038022025033008027030038014033017020027002035038022025027035011030032016035019022030005024027035011030037014017024,[7, 11, 22, 28, 29, 35, 42, 43, 54, 55, 63, 74, 123, 130, 136, 148, 159, 172]⟩,
  ⟨1675446289944,78,[(2, 3), (3, 1), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,37024027029037014032034018037021024032008034037021024026034011029031015034018021029005035038022025027035012030032017035020022030006032035019038022024032009027029037014032017019027003033036020023026033010028030015033018020028004030033017036020023030007025027035012030015017025001031034018037021024031008026029036013032016018026002028031015034018021028005023026033010029036013015023,[154, 163, 166]⟩,
  ⟨1954687338268,79,[(2, 2), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,38025028030038015033035019038022025033009027030038014033017020027003036023026028036013031033018036021023031007025028036012031039015018025001034037021024027034011029031016034019021029005024026034010029037013016024,[154, 159, 167]⟩,
  ⟨2199023255550,79,[(2, 1), (3, 1), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)],2,0,37038028030030020031031021033023024013033034023035025026016036026027017028018019009039028029019031021021011032022022012024014015035004034035025037027027017038028028018030020021010030031020032022023013033023024014025015016036006036025026016028018018038008029019019009021011012032001035036026038028028018029030019031021022012031032021033023024014034024025015027016017037007037027027017029019019009030020021010022012013033002032033023035025025015036026027016028018019009038028029018030020021011031021022012024013014034004034024024014026016016036006027017018038007019009010030,[156, 165, 169]⟩,
  ⟨2199023255551,80,[(13367, 1), (164511353, 1)],3,1000,27,[176]⟩,
  ⟨2199023255552,81,[(2, 41)],4,2001000,39037035033031029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 121, 127, 133, 135, 144, 153, 162, 170, 176, 177]⟩,
  ⟨2345624805922,79,[(2, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],2,0,22027028031010030031035014036018019022001037038021025026029008028030033012034037016038018021,[]⟩,
  ⟨2513169434916,79,[(2, 2), (3, 2), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,38025028030038015033035019038022025033009035038022025027035012030032016035019022030006032035019038022024032009027029037013032016019027003036023026028036013031033018036021023031007033036020023025033010028030038015033018020028004030033017036020022030007025027035012030038015017025001034037021024027034011029031016034019021029005031034018037021024031008026028036013031016018026002028031015034018021028005023025033010028036013015023,[154, 166]⟩,
  ⟨2932031007402,80,[(2, 1), (3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,39026029031039016034036020023026034010028031039015034018021028004036039023026028036013031033017036020023031007025028036012031038015018025001037024027029037014032034019037022024032008026029037013032016019026002034037021024026034011029031039016034019021029005023026034010029037013016023,[159, 167, 173]⟩,
  ⟨3518437208883,81,[(3, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],2,0,24029030033012032033037016038020021024002038039021026027030009029030034013035038017039018021,[171]⟩,
  ⟨4398046511102,81,[(2, 1), (13367, 1), (164511353, 1)],2,0,28001026,[177]⟩,
  ⟨4398046511103,82,[(3, 2), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],3,1000,28031033017036038022025028036011030033017036020023030005038025028030038014033035019038022025033008027030038014033040017020027002035038022041025027035011030032040016035019022030005040024027035011030037014040017024,[7, 11, 17, 22, 28, 29, 35, 36, 42, 43, 49, 54, 55, 63, 66, 68, 74, 82, 123, 130, 136, 140, 148, 159, 164, 173, 183]⟩,
  ⟨4398046511104,83,[(2, 42)],4,2001000,41039037035033031029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 121, 127, 133, 135, 144, 153, 162, 170, 178, 183, 184]⟩,
  ⟨4691249611844,81,[(2, 2), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],2,0,24029030033012032033037016038020021024003039023027028031010030032035014036039018020023001037038021025026029008028030033012034037016038018021,[179]⟩,
  ⟨5026338869832,81,[(2, 3), (3, 2), (7, 1), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,27030032017035037021024027035011037024027029037014032034018037021024032008034037021024026034011029031039015034018021029005038025028030038015033035020038023025033009035038022025027035012030032017035020022030006032035019038022024032009027029037014032017019027003036039023026029036013031033018036021023031007033036020039023026033010028030038015033018020028004030033017036020023030007025027035012030038015017025001034037021024027034011029032039016035019021029005031034018037021024031008026029036013032039016018026002028031039015034018021028005039023026033010029036013039015023,[154, 163, 166, 174, 180]⟩,
  ⟨5026338869833,82,[(31, 1), (73, 1), (151, 1), (631, 1), (23311, 1)],3,1000,35039022024028037010026030040012032014018028,[1, 37, 187]⟩,
  ⟨5864062014804,82,[(2, 2), (3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,28031033018036038022025028036012030033017036020023030006038025028030038015033035019038022025033009027030038014033017020027003039026029031039016034036021039024026034010028031039015034018021028004036039023026028036013031033018036021023031007025028036012031039015018025001037040024027030037014032034019037022024032008027029037013032040016019027002034037021040024027034011029031039016034019021029005040024026034010029037013039016024,[154, 159, 166, 167, 173, 175, 181]⟩,
  ⟨5864062014805,83,[(5, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],3,1000,26031032035014034035039018040022023026004038040022026028031010030031034013035038017040019022,[0, 6, 13, 16, 19, 20, 23, 33, 41, 45, 48, 51, 62, 75, 78, 79, 81, 171, 189]⟩,
  ⟨7036874417766,82,[(2, 1), (3, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],2,0,25030031034013033034038017039021022025004039022027028031010030031035014036039018019022001040024028029032011031033036015037040019021024002037038021025026029008028030033012034037016038018021,[179]⟩,
  ⟨8796093022206,83,[(2, 1), (3, 2), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)],2,0,29032034019037039023026029037013031034018037021024031007039026029031039016034036020039023026034010028031039015034018021028004036039023026028036013031033017036020023031007025028036012031038015018025001040027030032040017035037022040025027035011029032040016035019022029005037040024027029037014032034019037022024032008026029037013032040016019026002034037021040024026034011029031039016034019021029005040023026034010029037013039016023,[159, 167, 173, 181, 184]⟩,
  ⟨8796093022207,84,[(431, 1), (9719, 1), (2099863, 1)],3,1000,18026041,[12, 84, 192]⟩,
  ⟨8796093022208,85,[(2, 43)],4,2001000,41039037035033031029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 121, 127, 133, 135, 144, 153, 162, 170, 178, 185, 192, 193]⟩,
  ⟨10052677739666,83,[(2, 1), (31, 1), (73, 1), (151, 1), (631, 1), (23311, 1)],2,0,36040023025029038011027031013033015019029001034038021040023027037009025029039011031013017027,[188]⟩,
  ⟨11728124029610,84,[(2, 1), (5, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],2,0,27032033036015035036040019041023024027006039041023027029032011031032035014036039018041020023001026030031034013033035038017039021023026004037039021025027030009029030033012034038017039018021,[179, 190]⟩,
  ⟨17592186044414,85,[(2, 1), (431, 1), (9719, 1), (2099863, 1)],2,0,19027001042017025040,[193]⟩,
  ⟨17592186044415,86,[(3, 1), (5, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],3,1000,29034035038017037038042021042025026029007041042025029031034013033034037016038041020022025002043026031032035014034035039018040022023026004038040022026028031010030031034013035038017040019022,[0, 3, 6, 10, 13, 16, 18, 19, 20, 21, 23, 26, 27, 30, 33, 41, 45, 47, 48, 51, 53, 58, 59, 62, 64, 72, 75, 78, 79, 81, 86, 88, 90, 91, 171, 182, 190, 197]⟩,
  ⟨17592186044416,87,[(2, 44)],4,2001000,43041039037035033031029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 121, 127, 133, 135, 144, 153, 162, 170, 178, 185, 194, 197, 198]⟩,
  ⟨23456248059220,86,[(2, 2), (5, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],2,0,29034035038017037038042021025026029008041025029031034013033034037016038041020022025003028032033036015035037040019041023025028006039041023027029032011031032035014036040019041020023001042026030031034013033035038017039042021023026004037039042021025027030009029031034013034038017039018021,[179, 186, 190, 196]⟩,
  ⟨23456248059221,87,[(47, 1), (178481, 1), (2796203, 1)],3,1000,12034042,[2, 85, 200]⟩,
  ⟨35184372088830,87,[(2, 1), (3, 1), (5, 1), (23, 1), (89, 1), (397, 1), (683, 1), (2113, 1)],2,0,30035036039018038039043022026027030009042026030032035014034035038017039042021023026004027032033036015035036040019041023024027006039041023027029032011031032035014036039018041020023001029033034037016036038041020042024026029007040042024028030033012032033036015037041020042021024002042026030031034013033035038017039042021023026004037039042021025027030009029030033012034038017039018021,[179, 190, 191, 196, 198]⟩,
  ⟨35184372088831,88,[(7, 1), (31, 1), (73, 1), (151, 1), (631, 1), (23311, 1)],3,1000,41028030034043015032036018038020024034005036040022042024028038010027031040012033042015019029,[1, 9, 14, 15, 32, 34, 37, 38, 40, 46, 50, 52, 57, 60, 65, 67, 73, 80, 87, 145, 157, 188, 202]⟩,
  ⟨35184372088832,89,[(2, 45)],4,2001000,43041039037035033031029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 121, 127, 133, 135, 144, 153, 162, 170, 178, 185, 194, 199, 202, 203]⟩,
  ⟨46912496118442,88,[(2, 1), (47, 1), (178481, 1), (2796203, 1)],2,0,13035043001011033041,[201]⟩,
  ⟨70368744177662,89,[(2, 1), (7, 1), (31, 1), (73, 1), (151, 1), (631, 1), (23311, 1)],2,0,42029031035017033037019039021025035007037041023043025029039011028032041014034043016020030001040027029033043015031035017037019023033005035039022041023027037010043026030040012032041014018028,[1, 188, 195, 203]⟩,
  ⟨70368744177663,90,[(3, 1), (47, 1), (178481, 1), (2796203, 1)],3,1000,15037002045012034042,[2, 8, 85, 92, 201, 206]⟩,
  ⟨70368744177664,91,[(2, 46)],4,2001000,45043041039037035033031029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 121, 127, 133, 135, 144, 153, 162, 170, 178, 185, 194, 199, 204, 206, 207]⟩,
  ⟨140737488355326,91,[(2, 1), (3, 1), (47, 1), (178481, 1), (2796203, 1)],2,0,16038004013035043001014036044002044011033041,[201, 205, 207]⟩,
  ⟨140737488355327,92,[(2351, 1), (4513, 1), (13264529, 1)],3,1000,45023025,[24, 25, 94, 209]⟩,
  ⟨140737488355328,93,[(2, 47)],4,2001000,45043041039037035033031029027025023021019017015013011009007005003001,[71, 76, 83, 89, 93, 95, 96, 97, 99, 100, 104, 106, 111, 115, 121, 127, 133, 135, 144, 153, 162, 170, 178, 185, 194, 199, 204, 208, 209, 210]⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma table_checked : table.toList.all (checkRow ps table) = true := by
  decide +kernel

lemma covered : ∀ n : Fin 48, 46 ≤ n.val →
    table.toList.any (fun r => r.m == 2^n.val && decide (2*n.val ≤ r.k+1)) = true := by
  decide +kernel

theorem all_range : ∀ n, 46 ≤ n → n ≤ 47 → ∀ k < 2*n, ¬ Reachable (2^n) k := by
  intro n hn hn' k hk hr
  have h : table.toList.any (fun r => r.m == 2^n && decide (2*n ≤ r.k+1)) = true :=
    covered ⟨n, by omega⟩ hn
  obtain ⟨r,hm,h'⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
  have hh : ¬ Reachable r.m r.k := rows_sound primes_sound table_checked (r.m+1) r hm (by omega)
  rw [h'.1] at hh
  exact hh (hr.le (by omega))

#print axioms all_range
end PowerTwoRange46to47
