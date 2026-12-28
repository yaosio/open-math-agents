import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

open scoped Matrix BigOperators
namespace DegreeCertificate

/-- An integer vector of even coordinate sum evaluates to an even vector on a
matrix whose entries have constant parity along each row. -/
theorem even_mulVec {ι κ : Type*} [Fintype κ]
    (D : Matrix ι κ ℤ) (x : κ → ℤ)
    (hpar : ∀ i, ∃ b : ℤ, ∀ j, D i j % 2 = b % 2)
    (he : Even (∑ j, x j)) : ∀ i, ∃ k : ℤ, (D *ᵥ x) i = 2*k := by
  classical
  obtain ⟨v,hv⟩ := he
  intro i
  obtain ⟨b,hb⟩ := hpar i
  let q (j : κ) : ℤ := (D i j-b)/2
  have hrow (j : κ) : D i j = b+2*q j := by
    dsimp [q]
    have := hb j
    omega
  refine ⟨b*v + ∑ j, q j*x j, ?_⟩
  rw [Matrix.mulVec_apply_eq_sum]
  simp_rw [hrow,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [hv]
  ring

/-- An integer certificate for solving degree/balance equations with
nonnegative integer coefficients. Only the right-inverse identity is needed;
a checker can verify both scaled inverse identities if desired. -/
theorem solve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M D : Matrix ι ι ℤ) (x : ι → ℤ)
    (hinv : M * D = (2 : ℤ) • (1 : Matrix ι ι ℤ))
    (hpar : ∀ i, ∃ b : ℤ, ∀ j, D i j % 2 = b % 2)
    (he : Even (∑ j, x j)) (hn : ∀ i, 0 ≤ (D *ᵥ x) i) :
    ∃ u : ι → ℕ, M *ᵥ (fun i => (u i : ℤ)) = x := by
  classical
  choose z hz using even_mulVec D x hpar he
  have h1 : D *ᵥ x = (2 : ℤ) • z := by
    funext i
    simpa only [Pi.smul_apply,smul_eq_mul] using hz i
  have h2 : (2 : ℤ) • (M *ᵥ z) = (2 : ℤ) • x := by
    rw [← Matrix.mulVec_smul, ← h1, Matrix.mulVec_mulVec, hinv,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have h3 : M *ᵥ z = x := by
    funext i
    have hh := congrFun h2 i
    simp only [Pi.smul_apply,smul_eq_mul] at hh
    omega
  have hp (i : ι) : 0 ≤ z i := by
    have hh := hn i
    rw [hz i] at hh
    omega
  refine ⟨fun i => (z i).toNat, ?_⟩
  have hc : (fun i => ((z i).toNat : ℤ)) = z := by
    funext i
    exact Int.toNat_of_nonneg (hp i)
  rw [hc,h3]

/-- Nonnegativity on every ray proves nonnegativity at every nonnegative
rational combination of those rays. This is the inference used at each leaf. -/
theorem cone_nonneg {ι κ ρ : Type*} [Fintype κ] [Fintype ρ]
    (D : Matrix ι κ ℚ) (ray : ρ → κ → ℚ) (coeff : ρ → ℚ) (x : κ → ℚ)
    (hx : x = ∑ j, coeff j • ray j) (hc : ∀ j, 0 ≤ coeff j)
    (hr : ∀ i j, 0 ≤ (D *ᵥ ray j) i) : ∀ i, 0 ≤ (D *ᵥ x) i := by
  classical
  intro i
  rw [hx,Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hc j) (hr i j))

#print axioms solve
#print axioms cone_nonneg
end DegreeCertificate
