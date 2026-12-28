import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! Local ratio estimates for exponential-divisor sums. The proper-divisor
geometric-sum argument is adapted from DanielP-clario's LTS reduction
oeis-a054979.R1.H2.R2.H2.R2, and generalized to an arbitrary certified gap.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a054979.R1.H2.R2.H2.R2.lean -/
namespace ExponentialRatio
open Finset

def S (p a : ℕ) : ℕ := ∑ b ∈ a.divisors, p ^ b

def ratio (p a : ℕ) : ℚ := (S p a : ℚ) / (p : ℚ) ^ a

theorem proper_divisor_bound {a b : ℕ} (hb : b ∈ a.properDivisors) : b ≤ a/2 := by
  obtain ⟨⟨d,hbd⟩,hlt⟩ := Nat.mem_properDivisors.mp hb
  have hd : 2 ≤ d := by by_contra! hd; interval_cases d <;> simp_all
  have ht := Nat.mul_le_mul_left b hd
  omega

theorem ratio_bound {p a r : ℕ} (hp : 2 ≤ p) (ha : 0 < a)
    (hr : a/2+1 ≤ a-r) (hra : r ≤ a) :
    ratio p a ≤ 1 + 1 / ((p : ℚ)^r * ((p : ℚ)-1)) := by
  have hpq : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℚ) < p := by linarith
  have hp1 : (0:ℚ) < (p:ℚ)-1 := by linarith
  have hsub : a.properDivisors ⊆ range (a/2+1) := by
    intro b hb
    exact mem_range.mpr (by have := proper_divisor_bound hb; omega)
  have hsle : ∑ i ∈ a.properDivisors, (p:ℚ)^i ≤ ∑ i ∈ range (a/2+1), (p:ℚ)^i :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hpow : (p:ℚ)^(a/2+1) ≤ (p:ℚ)^(a-r) := pow_le_pow_right₀ (by linarith) hr
  have hs : (∑ i ∈ a.properDivisors, (p:ℚ)^i) ≤ (p:ℚ)^(a-r)/((p:ℚ)-1) := by
    apply (le_div_iff₀ hp1).mpr
    calc
      _ ≤ (∑ i ∈ range (a/2+1), (p:ℚ)^i)*((p:ℚ)-1) :=
        mul_le_mul_of_nonneg_right hsle hp1.le
      _ = (p:ℚ)^(a/2+1)-1 := geom_sum_mul _ _
      _ ≤ _ := by linarith
  have hexp : (p:ℚ)^a = (p:ℚ)^(a-r)*(p:ℚ)^r := by rw [← pow_add]; congr 1; omega
  have hid : (p:ℚ)^a * (1 / ((p:ℚ)^r*((p:ℚ)-1))) = (p:ℚ)^(a-r)/((p:ℚ)-1) := by
    rw [hexp]
    field_simp [hp0.ne', hp1.ne']
  unfold ratio S
  rw [div_le_iff₀ (pow_pos hp0 _), mul_comm, mul_add, mul_one, hid,
    ← Nat.cons_self_properDivisors ha.ne', Finset.sum_cons]
  push_cast
  linarith only [hs]

theorem tail {p a : ℕ} (hp : 2 ≤ p) (ha : 3 ≤ a) :
    ratio p a ≤ 1+1/((p:ℚ)*((p:ℚ)-1)) := by
  simpa using ratio_bound (r := 1) hp (by omega : 0<a) (by omega) (by omega)

theorem large_exponent {p a : ℕ} (hp : 2 ≤ p) (ha : 7 ≤ a) :
    ratio p a ≤ 1+1/((p:ℚ)^3*((p:ℚ)-1)) :=
  ratio_bound hp (by omega) (by omega) (by omega)

theorem five {p : ℕ} (hp : 2 ≤ p) :
    ratio p 5 ≤ 1+1/((p:ℚ)^3*((p:ℚ)-1)) := by
  have hpq : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℚ) < p := by linarith
  have hp1 : (0:ℚ) < (p:ℚ)-1 := by linarith
  unfold ratio S
  rw [Nat.Prime.divisors (by decide : Nat.Prime 5)]
  norm_num
  rw [div_le_iff₀ (pow_pos hp0 _)]
  have h : ((p:ℚ)-1)⁻¹ * ((p:ℚ)^3)⁻¹ * (p:ℚ)^5 =
      (p:ℚ)^2/((p:ℚ)-1) := by field_simp [hp0.ne',hp1.ne']
  rw [add_mul,one_mul,h]
  have h' : (p:ℚ) ≤ (p:ℚ)^2/((p:ℚ)-1) := by
    apply (le_div_iff₀ hp1).mpr
    nlinarith
  linarith

end ExponentialRatio
