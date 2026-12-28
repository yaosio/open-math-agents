import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

open Finset
namespace PhaseDivisibility

/-- A Boolean phase presented as a product over its monomials. -/
def phase {n : ℕ} (M : Finset (Finset (Fin n))) (x : Finset (Fin n)) : ℤ :=
  ∏ m ∈ M, (1 + if m ⊆ x then (-2 : ℤ) else 0)

theorem monomial_product {n : ℕ} (T : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    (∏ m ∈ T, if m ⊆ x then (-2 : ℤ) else 0) =
      if T.biUnion id ⊆ x then (-2 : ℤ) ^ T.card else 0 := by
  classical
  by_cases h : ∀ m ∈ T, m ⊆ x
  · have hh : T.biUnion id ⊆ x := Finset.biUnion_subset.mpr h
    rw [if_pos hh]
    rw [Finset.prod_congr rfl (fun m hm => if_pos (h m hm)), Finset.prod_const]
  · have hh : ¬ T.biUnion id ⊆ x := fun h' => h (Finset.biUnion_subset.mp h')
    rw [if_neg hh]
    push Not at h
    obtain ⟨m, hm, hx⟩ := h
    exact Finset.prod_eq_zero hm (if_neg hx)

theorem phase_expand {n : ℕ} (M : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    phase M x = ∑ T ∈ M.powerset,
      if T.biUnion id ⊆ x then (-2 : ℤ) ^ T.card else 0 := by
  classical
  unfold phase
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro T hT
  exact monomial_product T x

theorem superset_sum {n : ℕ} (U : Finset (Fin n)) (c : ℤ) :
    (∑ x : Finset (Fin n), if U ⊆ x then c else 0) =
      c * (2 : ℤ) ^ (n - U.card) := by
  classical
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter fun x : Finset (Fin n) => U ⊆ x) =
      Finset.Icc U Finset.univ := by
    ext x
    simp
  rw [h, Finset.sum_const, nsmul_eq_mul, Finset.card_Icc_finset (Finset.subset_univ U)]
  simp [mul_comm]

theorem phase_sum {n : ℕ} (M : Finset (Finset (Fin n))) :
    (∑ x : Finset (Fin n), phase M x) =
      ∑ T ∈ M.powerset, (-2 : ℤ)^T.card * (2 : ℤ)^(n - (T.biUnion id).card) := by
  classical
  simp only [phase_expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  exact superset_sum _ _

theorem exponent_bound {n d k : ℕ} (hd : 1 ≤ d)
    (hk : k = 0 ∨ d * (k-1) < n) (M T : Finset (Finset (Fin n)))
    (hTM : T ⊆ M) (hM : ∀ m ∈ M, m.card ≤ d) :
    k ≤ T.card + (n - (T.biUnion id).card) := by
  classical
  have h₁ : (T.biUnion id).card ≤ T.card * d := by
    calc
      (T.biUnion id).card ≤ ∑ m ∈ T, m.card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ T, d := Finset.sum_le_sum (fun m hm => hM m (hTM hm))
      _ = T.card * d := by simp
  have h₂ : (T.biUnion id).card ≤ n := by simpa using Finset.card_le_univ (T.biUnion id)
  by_contra! hf
  rcases hk with h0 | hlt
  · omega
  have h₃ : T.card + (n - (T.biUnion id).card) ≤ k-1 := by omega
  have h₄ := Nat.mul_le_mul_left d h₃
  rw [Nat.mul_add] at h₄
  have h₅ : n - (T.biUnion id).card ≤ d * (n - (T.biUnion id).card) := by
    simpa using Nat.mul_le_mul_right (n - (T.biUnion id).card) hd
  rw [Nat.mul_comm T.card d] at h₁
  omega

theorem phase_divisibility {n d k : ℕ} (hd : 1 ≤ d)
    (hk : k = 0 ∨ d * (k-1) < n) (M : Finset (Finset (Fin n)))
    (hM : ∀ m ∈ M, m.card ≤ d) :
    (2 : ℤ)^k ∣ ∑ x : Finset (Fin n), phase M x := by
  classical
  rw [phase_sum]
  apply Finset.dvd_sum
  intro T hT
  have he := exponent_bound hd hk M T (Finset.mem_powerset.mp hT) hM
  have hh : (2 : ℤ)^k ∣ (2 : ℤ)^(T.card + (n - (T.biUnion id).card)) :=
    pow_dvd_pow _ he
  rw [pow_add] at hh
  rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow, mul_assoc]
  exact dvd_mul_of_dvd_right hh _

/-- Integer combination representing a point has a forced power-of-two denominator. -/
theorem denominator {n d k r : ℕ} (hd : 1 ≤ d)
    (hk : k = 0 ∨ d * (k-1) < n)
    (M : Fin r → Finset (Finset (Fin n))) (A : Fin r → ℤ)
    (hM : ∀ j m, m ∈ M j → m.card ≤ d)
    (D : ℤ) (x₀ : Finset (Fin n))
    (hrep : ∀ x : Finset (Fin n), (∑ j, A j * phase (M j) x) =
      if x = x₀ then D else 0) : (2 : ℤ)^k ∣ D := by
  classical
  have hs : (∑ x : Finset (Fin n), ∑ j, A j * phase (M j) x) = D := by
    simp_rw [hrep]
    simp
  rw [Finset.sum_comm] at hs
  simp_rw [← Finset.mul_sum] at hs
  rw [← hs]
  exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (phase_divisibility hd hk _ (hM j)) _)

theorem phase_abs {n : ℕ} (M : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    |phase M x| = 1 := by
  classical
  unfold phase
  induction M using Finset.induction_on with
  | empty => simp
  | @insert m M hm ih =>
    rw [Finset.prod_insert hm, abs_mul, ih, mul_one]
    split <;> norm_num

theorem bounded_integer_coefficients {n d k r : ℕ} (hd : 1 ≤ d)
    (hk : k = 0 ∨ d * (k-1) < n)
    (M : Fin r → Finset (Finset (Fin n))) (A : Fin r → ℤ)
    (hM : ∀ j m, m ∈ M j → m.card ≤ d)
    (D W : ℤ) (hD : 0 < D) (hW : ∀ j, |A j| ≤ W) (x₀ : Finset (Fin n))
    (hrep : ∀ x : Finset (Fin n), (∑ j, A j * phase (M j) x) =
      if x = x₀ then D else 0) : (2 : ℤ)^k ≤ (r : ℤ) * W := by
  classical
  obtain ⟨e, he⟩ := denominator hd hk M A hM D x₀ hrep
  have hp : 0 < (2 : ℤ)^k := by positivity
  have hepos : 0 < e := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hp.le h
    omega
  have hlow : (2 : ℤ)^k ≤ D := by
    rw [he]
    simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ e by omega) hp.le
  have hr : (∑ j, A j * phase (M j) x₀) = D := by simpa using hrep x₀
  calc
    (2 : ℤ)^k ≤ D := hlow
    _ = |∑ j, A j * phase (M j) x₀| := by rw [hr, abs_of_pos hD]
    _ ≤ ∑ j, |A j * phase (M j) x₀| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin r, W := by
      apply Finset.sum_le_sum
      intro j hj
      simpa [abs_mul, phase_abs] using hW j
    _ = (r : ℤ) * W := by simp

#print axioms bounded_integer_coefficients
#print axioms phase_divisibility
#print axioms denominator
end PhaseDivisibility
