import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
open Finset
namespace PlateauActivation
noncomputable section
set_option linter.unusedSimpArgs false
def f (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, n.factorization p * p ^ (n.factorization p - 1)

private theorem f_nz (n : ℕ) : f n ≠ 0 := by
  unfold f
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact Nat.mul_ne_zero (Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support by simpa using hp))
    (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
private theorem f_fac (n : ℕ) :
    (f n).factorization = ∑ p ∈ n.primeFactors,
      ((n.factorization p).factorization + Finsupp.single p (n.factorization p - 1)) := by
  unfold f
  rw [Nat.factorization_prod]
  · apply Finset.sum_congr rfl
    intro p hp
    have hn : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by simpa using hp)
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_mul hn (pow_ne_zero _ hpr.ne_zero), hpr.factorization_pow]
  · intro p hp
    exact Nat.mul_ne_zero (Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support by simpa using hp))
      (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)

private lemma pr3 : Nat.Prime 3 := by norm_num
private lemma pr5 : Nat.Prime 5 := by norm_num
private lemma pr7 : Nat.Prime 7 := by norm_num
private lemma pr11 : Nat.Prime 11 := by norm_num
private lemma pr13 : Nat.Prime 13 := by norm_num
private lemma pr31 : Nat.Prime 31 := by norm_num
private lemma pr43 : Nat.Prime 43 := by norm_num
private lemma pr53 : Nat.Prime 53 := by norm_num
private lemma pr97 : Nat.Prime 97 := by norm_num
private lemma pr107 : Nat.Prime 107 := by norm_num
private lemma pr109 : Nat.Prime 109 := by norm_num
private lemma pr149 : Nat.Prime 149 := by norm_num
private lemma pr433 : Nat.Prime 433 := by norm_num
private lemma pr3169 : Nat.Prime 3169 := by norm_num
private lemma pr12037 : Nat.Prime 12037 := by norm_num
def g0 : ℕ →₀ ℕ := Finsupp.single 5 93093 + Finsupp.single 7 113685 + Finsupp.single 11 132405 + Finsupp.single 13 41195
private theorem g0_sup : g0.support = ({5, 7, 11, 13} : Finset ℕ) := by
  ext p; simp only [Finsupp.mem_support_iff, g0, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h5 : p = 5
  · simp [h5]
  by_cases h7 : p = 7
  · simp [h7]
  by_cases h11 : p = 11
  · simp [h11]
  by_cases h13 : p = 13
  · simp [h13]
  simp [h5, Ne.symm h5, h7, Ne.symm h7, h11, Ne.symm h11, h13, Ne.symm h13]
private theorem g0_prime : ∀ p ∈ g0.support, Nat.Prime p := by
  rw [g0_sup]; intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals norm_num
def x0 : ℕ := g0.prod (· ^ ·)
private theorem x0_nz : x0 ≠ 0 := by
  apply Finsupp.prod_ne_zero_iff.mpr; intro p hp; exact pow_ne_zero _ (g0_prime p hp).ne_zero
private theorem x0_fac : x0.factorization = g0 := Nat.prod_pow_factorization_eq_self g0_prime
private theorem x0_pf : x0.primeFactors = ({5, 7, 11, 13} : Finset ℕ) := by
  rw [← Nat.support_factorization, x0_fac, g0_sup]
def g1 : ℕ →₀ ℕ := Finsupp.single 3 3 + Finsupp.single 5 93095 + Finsupp.single 7 113687 + Finsupp.single 11 132407 + Finsupp.single 13 41197 + Finsupp.single 31 1 + Finsupp.single 53 1 + Finsupp.single 97 1 + Finsupp.single 107 1
private theorem g1_sup : g1.support = ({3, 5, 7, 11, 13, 31, 53, 97, 107} : Finset ℕ) := by
  ext p; simp only [Finsupp.mem_support_iff, g1, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h3 : p = 3
  · simp [h3]
  by_cases h5 : p = 5
  · simp [h5]
  by_cases h7 : p = 7
  · simp [h7]
  by_cases h11 : p = 11
  · simp [h11]
  by_cases h13 : p = 13
  · simp [h13]
  by_cases h31 : p = 31
  · simp [h31]
  by_cases h53 : p = 53
  · simp [h53]
  by_cases h97 : p = 97
  · simp [h97]
  by_cases h107 : p = 107
  · simp [h107]
  simp [h3, Ne.symm h3, h5, Ne.symm h5, h7, Ne.symm h7, h11, Ne.symm h11, h13, Ne.symm h13, h31, Ne.symm h31, h53, Ne.symm h53, h97, Ne.symm h97, h107, Ne.symm h107]
private theorem g1_prime : ∀ p ∈ g1.support, Nat.Prime p := by
  rw [g1_sup]; intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num
def x1 : ℕ := g1.prod (· ^ ·)
private theorem x1_nz : x1 ≠ 0 := by
  apply Finsupp.prod_ne_zero_iff.mpr; intro p hp; exact pow_ne_zero _ (g1_prime p hp).ne_zero
private theorem x1_fac : x1.factorization = g1 := Nat.prod_pow_factorization_eq_self g1_prime
private theorem x1_pf : x1.primeFactors = ({3, 5, 7, 11, 13, 31, 53, 97, 107} : Finset ℕ) := by
  rw [← Nat.support_factorization, x1_fac, g1_sup]
def g2 : ℕ →₀ ℕ := Finsupp.single 3 3 + Finsupp.single 5 93095 + Finsupp.single 7 113687 + Finsupp.single 11 132407 + Finsupp.single 13 41197 + Finsupp.single 43 1 + Finsupp.single 109 1 + Finsupp.single 149 1 + Finsupp.single 433 1 + Finsupp.single 3169 1 + Finsupp.single 12037 1
private theorem g2_sup : g2.support = ({3, 5, 7, 11, 13, 43, 109, 149, 433, 3169, 12037} : Finset ℕ) := by
  ext p; simp only [Finsupp.mem_support_iff, g2, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h3 : p = 3
  · simp [h3]
  by_cases h5 : p = 5
  · simp [h5]
  by_cases h7 : p = 7
  · simp [h7]
  by_cases h11 : p = 11
  · simp [h11]
  by_cases h13 : p = 13
  · simp [h13]
  by_cases h43 : p = 43
  · simp [h43]
  by_cases h109 : p = 109
  · simp [h109]
  by_cases h149 : p = 149
  · simp [h149]
  by_cases h433 : p = 433
  · simp [h433]
  by_cases h3169 : p = 3169
  · simp [h3169]
  by_cases h12037 : p = 12037
  · simp [h12037]
  simp [h3, Ne.symm h3, h5, Ne.symm h5, h7, Ne.symm h7, h11, Ne.symm h11, h13, Ne.symm h13, h43, Ne.symm h43, h109, Ne.symm h109, h149, Ne.symm h149, h433, Ne.symm h433, h3169, Ne.symm h3169, h12037, Ne.symm h12037]
private theorem g2_prime : ∀ p ∈ g2.support, Nat.Prime p := by
  rw [g2_sup]; intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num
def x2 : ℕ := g2.prod (· ^ ·)
private theorem x2_nz : x2 ≠ 0 := by
  apply Finsupp.prod_ne_zero_iff.mpr; intro p hp; exact pow_ne_zero _ (g2_prime p hp).ne_zero
private theorem x2_fac : x2.factorization = g2 := Nat.prod_pow_factorization_eq_self g2_prime
private theorem x2_pf : x2.primeFactors = ({3, 5, 7, 11, 13, 43, 109, 149, 433, 3169, 12037} : Finset ℕ) := by
  rw [← Nat.support_factorization, x2_fac, g2_sup]
private theorem fac1 : (1:ℕ).factorization = 0 := by simp
private theorem fac3 : (3:ℕ).factorization = Finsupp.single 3 1 := pr3.factorization
private theorem fac41195 : (41195:ℕ).factorization = Finsupp.single 5 1 + Finsupp.single 7 1 + Finsupp.single 11 1 + Finsupp.single 107 1 := by
  have he : (41195:ℕ) = (5 ^ 1) * (7 ^ 1) * (11 ^ 1) * (107 ^ 1) := by decide
  rw [he, Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), pr5.factorization_pow, pr7.factorization_pow, pr11.factorization_pow, pr107.factorization_pow]
private theorem fac41197 : (41197:ℕ).factorization = Finsupp.single 13 1 + Finsupp.single 3169 1 := by
  have he : (41197:ℕ) = (13 ^ 1) * (3169 ^ 1) := by decide
  rw [he, Nat.factorization_mul (by positivity) (by positivity), pr13.factorization_pow, pr3169.factorization_pow]
private theorem fac93093 : (93093:ℕ).factorization = Finsupp.single 3 1 + Finsupp.single 7 1 + Finsupp.single 11 1 + Finsupp.single 13 1 + Finsupp.single 31 1 := by
  have he : (93093:ℕ) = (3 ^ 1) * (7 ^ 1) * (11 ^ 1) * (13 ^ 1) * (31 ^ 1) := by decide
  rw [he, Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), pr3.factorization_pow, pr7.factorization_pow, pr11.factorization_pow, pr13.factorization_pow, pr31.factorization_pow]
private theorem fac93095 : (93095:ℕ).factorization = Finsupp.single 5 1 + Finsupp.single 43 1 + Finsupp.single 433 1 := by
  have he : (93095:ℕ) = (5 ^ 1) * (43 ^ 1) * (433 ^ 1) := by decide
  rw [he, Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), pr5.factorization_pow, pr43.factorization_pow, pr433.factorization_pow]
private theorem fac113685 : (113685:ℕ).factorization = Finsupp.single 3 1 + Finsupp.single 5 1 + Finsupp.single 11 1 + Finsupp.single 13 1 + Finsupp.single 53 1 := by
  have he : (113685:ℕ) = (3 ^ 1) * (5 ^ 1) * (11 ^ 1) * (13 ^ 1) * (53 ^ 1) := by decide
  rw [he, Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), pr3.factorization_pow, pr5.factorization_pow, pr11.factorization_pow, pr13.factorization_pow, pr53.factorization_pow]
private theorem fac113687 : (113687:ℕ).factorization = Finsupp.single 7 1 + Finsupp.single 109 1 + Finsupp.single 149 1 := by
  have he : (113687:ℕ) = (7 ^ 1) * (109 ^ 1) * (149 ^ 1) := by decide
  rw [he, Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), pr7.factorization_pow, pr109.factorization_pow, pr149.factorization_pow]
private theorem fac132405 : (132405:ℕ).factorization = Finsupp.single 3 1 + Finsupp.single 5 1 + Finsupp.single 7 1 + Finsupp.single 13 1 + Finsupp.single 97 1 := by
  have he : (132405:ℕ) = (3 ^ 1) * (5 ^ 1) * (7 ^ 1) * (13 ^ 1) * (97 ^ 1) := by decide
  rw [he, Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by positivity) (by positivity), pr3.factorization_pow, pr5.factorization_pow, pr7.factorization_pow, pr13.factorization_pow, pr97.factorization_pow]
private theorem fac132407 : (132407:ℕ).factorization = Finsupp.single 11 1 + Finsupp.single 12037 1 := by
  have he : (132407:ℕ) = (11 ^ 1) * (12037 ^ 1) := by decide
  rw [he, Nat.factorization_mul (by positivity) (by positivity), pr11.factorization_pow, pr12037.factorization_pow]
theorem fx0 : f x0 = x1 := by
  apply Nat.factorization_inj (f_nz _) x1_nz
  rw [f_fac, x0_pf, x0_fac, x1_fac]
  simp [g0, g1, Finset.sum_insert, Finset.sum_singleton, Finsupp.add_apply, Finsupp.single_apply, fac41195, fac93093, fac113685, fac132405]
  ext p
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply]
  by_cases h3 : p = 3
  · simp [h3]
  by_cases h5 : p = 5
  · simp [h5]
  by_cases h7 : p = 7
  · simp [h7]
  by_cases h11 : p = 11
  · simp [h11]
  by_cases h13 : p = 13
  · simp [h13]
  by_cases h31 : p = 31
  · simp [h31]
  by_cases h43 : p = 43
  · simp [h43]
  by_cases h53 : p = 53
  · simp [h53]
  by_cases h97 : p = 97
  · simp [h97]
  by_cases h107 : p = 107
  · simp [h107]
  by_cases h109 : p = 109
  · simp [h109]
  by_cases h149 : p = 149
  · simp [h149]
  by_cases h433 : p = 433
  · simp [h433]
  by_cases h3169 : p = 3169
  · simp [h3169]
  by_cases h12037 : p = 12037
  · simp [h12037]
  try simp [h3, Ne.symm h3, h5, Ne.symm h5, h7, Ne.symm h7, h11, Ne.symm h11, h13, Ne.symm h13, h31, Ne.symm h31, h43, Ne.symm h43, h53, Ne.symm h53, h97, Ne.symm h97, h107, Ne.symm h107, h109, Ne.symm h109, h149, Ne.symm h149, h433, Ne.symm h433, h3169, Ne.symm h3169, h12037, Ne.symm h12037]
theorem fx1 : f x1 = x2 := by
  apply Nat.factorization_inj (f_nz _) x2_nz
  rw [f_fac, x1_pf, x1_fac, x2_fac]
  simp [g1, g2, Finset.sum_insert, Finset.sum_singleton, Finsupp.add_apply, Finsupp.single_apply, fac1, fac3, fac41197, fac93095, fac113687, fac132407]
  ext p
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply]
  by_cases h3 : p = 3
  · simp [h3]
  by_cases h5 : p = 5
  · simp [h5]
  by_cases h7 : p = 7
  · simp [h7]
  by_cases h11 : p = 11
  · simp [h11]
  by_cases h13 : p = 13
  · simp [h13]
  by_cases h31 : p = 31
  · simp [h31]
  by_cases h43 : p = 43
  · simp [h43]
  by_cases h53 : p = 53
  · simp [h53]
  by_cases h97 : p = 97
  · simp [h97]
  by_cases h107 : p = 107
  · simp [h107]
  by_cases h109 : p = 109
  · simp [h109]
  by_cases h149 : p = 149
  · simp [h149]
  by_cases h433 : p = 433
  · simp [h433]
  by_cases h3169 : p = 3169
  · simp [h3169]
  by_cases h12037 : p = 12037
  · simp [h12037]
  try simp [h3, Ne.symm h3, h5, Ne.symm h5, h7, Ne.symm h7, h11, Ne.symm h11, h13, Ne.symm h13, h31, Ne.symm h31, h43, Ne.symm h43, h53, Ne.symm h53, h97, Ne.symm h97, h107, Ne.symm h107, h109, Ne.symm h109, h149, Ne.symm h149, h433, Ne.symm h433, h3169, Ne.symm h3169, h12037, Ne.symm h12037]
theorem fx2 : f x2 = x2 := by
  apply Nat.factorization_inj (f_nz _) x2_nz
  rw [f_fac, x2_pf, x2_fac]
  simp [g2, g2, Finset.sum_insert, Finset.sum_singleton, Finsupp.add_apply, Finsupp.single_apply, fac1, fac3, fac41197, fac93095, fac113687, fac132407]
  ext p
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply]
  by_cases h3 : p = 3
  · simp [h3]
  by_cases h5 : p = 5
  · simp [h5]
  by_cases h7 : p = 7
  · simp [h7]
  by_cases h11 : p = 11
  · simp [h11]
  by_cases h13 : p = 13
  · simp [h13]
  by_cases h31 : p = 31
  · simp [h31]
  by_cases h43 : p = 43
  · simp [h43]
  by_cases h53 : p = 53
  · simp [h53]
  by_cases h97 : p = 97
  · simp [h97]
  by_cases h107 : p = 107
  · simp [h107]
  by_cases h109 : p = 109
  · simp [h109]
  by_cases h149 : p = 149
  · simp [h149]
  by_cases h433 : p = 433
  · simp [h433]
  by_cases h3169 : p = 3169
  · simp [h3169]
  by_cases h12037 : p = 12037
  · simp [h12037]
  try simp [h3, Ne.symm h3, h5, Ne.symm h5, h7, Ne.symm h7, h11, Ne.symm h11, h13, Ne.symm h13, h31, Ne.symm h31, h43, Ne.symm h43, h53, Ne.symm h53, h97, Ne.symm h97, h107, Ne.symm h107, h109, Ne.symm h109, h149, Ne.symm h149, h433, Ne.symm h433, h3169, Ne.symm h3169, h12037, Ne.symm h12037]
theorem newPermanent : x0.factorization 3 = 0 ∧ (f x0).factorization 3 = 3 ∧ f (f (f x0)) = f (f x0) := by
  rw [fx0, fx1, fx2, x0_fac, x1_fac]
  simp [g0, g1, Finsupp.add_apply, Finsupp.single_apply]
theorem evenPlateau : x0.factorization 2 = 0 ∧ x1.factorization 2 = 0 ∧ x2.factorization 2 = 0 ∧ x2.factorization 3 = 3 := by
  rw [x0_fac, x1_fac, x2_fac]
  simp [g0, g1, g2, Finsupp.add_apply, Finsupp.single_apply]
end
end PlateauActivation
#print axioms PlateauActivation.newPermanent
#print axioms PlateauActivation.evenPlateau
