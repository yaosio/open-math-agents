import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! A reusable multiplicative covering certificate.

Each constraint bounds the product over one group of variables. Repeated,
overlapping groups are allowed, provided every variable occurs with the same
weighted multiplicity. This is useful for exact rational upper bounds on
a product subject to local incompatibility constraints. -/
namespace GroupBudget

open Finset
variable {P G : Type} [DecidableEq P]

theorem weighted_group_product (S : Finset P) (T : Finset G)
    (g : G → Finset P) (w : G → ℕ) (x : P → ℚ) (D : ℕ)
    (hsub : ∀ i ∈ T, g i ⊆ S)
    (hcover : ∀ p ∈ S, (∑ i ∈ T, (if p ∈ g i then w i else 0)) = D) :
    (∏ i ∈ T, (∏ p ∈ g i, x p) ^ w i) = (∏ p ∈ S, x p) ^ D := by
  classical
  calc
    _ = ∏ i ∈ T, ∏ p ∈ S, x p ^ (if p ∈ g i then w i else 0) := by
      apply prod_congr rfl
      intro i hi
      rw [← prod_pow]
      have he : S.filter (fun p => p ∈ g i) = g i := by
        ext p
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub i hi h, h⟩⟩
      rw [← he, prod_filter]
      apply prod_congr rfl
      intro p hp
      by_cases h : p ∈ g i <;> simp [h,hp]
    _ = ∏ p ∈ S, ∏ i ∈ T, x p ^ (if p ∈ g i then w i else 0) := by
      rw [prod_comm]
    _ = ∏ p ∈ S, x p ^ D := by
      apply prod_congr rfl
      intro p hp
      rw [prod_pow_eq_pow_sum, hcover p hp]
    _ = _ := prod_pow _ _ _

theorem bound (S : Finset P) (T : Finset G)
    (g : G → Finset P) (w : G → ℕ) (x : P → ℚ) (c : G → ℚ) (D : ℕ)
    (hsub : ∀ i ∈ T, g i ⊆ S)
    (hcover : ∀ p ∈ S, (∑ i ∈ T, (if p ∈ g i then w i else 0)) = D)
    (hx : ∀ p ∈ S, 0 ≤ x p)
    (hc : ∀ i ∈ T, (∏ p ∈ g i, x p) ≤ c i) :
    (∏ p ∈ S, x p) ^ D ≤ ∏ i ∈ T, c i ^ w i := by
  rw [← weighted_group_product S T g w x D hsub hcover]
  apply prod_le_prod
  · intro i hi
    apply pow_nonneg
    exact prod_nonneg (fun p hp => hx p (hsub i hi hp))
  · intro i hi
    exact pow_le_pow_left₀ (prod_nonneg (fun p hp => hx p (hsub i hi hp))) (hc i hi) _

end GroupBudget
