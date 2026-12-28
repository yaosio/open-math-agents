import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import QuadraticCriterion

open scoped BigOperators
namespace APNWalshProjection

abbrev V (n : ℕ) := Fin n → ZMod 2

def dot {n : ℕ} (a x : V n) : ZMod 2 := ∑ i, a i * x i

def sign (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

def χ {n : ℕ} (a x : V n) : ℤ := sign (dot a x)

lemma two_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have h := ZMod.val_lt z
  interval_cases hz : z.val
  · exact Or.inl ((ZMod.val_eq_zero _).mp hz)
  · exact Or.inr (ZMod.val_injective 2 (by rw [hz]; decide))

lemma sign_add (x y : ZMod 2) : sign (x+y) = sign x * sign y := by
  rcases two_cases x with hx|hx <;> rcases two_cases y with hy|hy <;>
    rw [hx,hy] <;> decide

lemma dot_add_left {n : ℕ} (a b x : V n) :
    dot (a+b) x = dot a x + dot b x := by
  simp [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {n : ℕ} (a x y : V n) :
    dot a (x+y) = dot a x + dot a y := by
  simp [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma χ_mul {n : ℕ} (a x y : V n) : χ a x * χ a y = χ a (x+y) := by
  simp only [χ,dot_add_right,sign_add]

lemma dot_basis {n : ℕ} (i : Fin n) (x : V n) :
    dot (fun j => if j=i then 1 else 0) x = x i := by
  classical
  simp [dot, ite_mul]

lemma sum_χ {n : ℕ} (x : V n) :
    (∑ a : V n, χ a x) = if x=0 then (Fintype.card (V n) : ℤ) else 0 := by
  classical
  by_cases hx : x=0
  · simp [hx,χ,dot,sign]
  · have hi : ∃ i, x i ≠ 0 := by
      contrapose! hx
      ext i
      exact hx i
    obtain ⟨i,hi⟩ := hi
    have hxi : x i = 1 := (two_cases (x i)).resolve_left hi
    let t : V n := fun j => if j=i then 1 else 0
    have ht : dot t x = 1 := by rw [dot_basis i x] <;> exact hxi
    have he : (∑ a : V n, χ a x) = -(∑ a : V n, χ a x) := by
      calc
        (∑ a : V n, χ a x) = ∑ a : V n, χ (a+t) x :=
          (Equiv.sum_comp (Equiv.addRight t) (fun a => χ a x)).symm
        _ = ∑ a : V n, -(χ a x) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [χ,dot_add_left,sign_add,ht]
          change sign (dot a x) * sign 1 = -sign (dot a x)
          norm_num [sign]
        _ = -(∑ a : V n, χ a x) := by simp
    rw [if_neg hx]
    omega

lemma add_self_zero {n : ℕ} (x : V n) : x+x=0 := by
  ext i
  rcases two_cases (x i) with h|h <;> simp [Pi.add_apply,h] <;> decide

lemma add_eq_zero_iff {n : ℕ} (x y : V n) : x+y=0 ↔ x=y := by
  constructor
  · intro h
    have hh : x+y+y=0+y := congrArg (·+y) h
    simpa [add_assoc,add_self_zero] using hh
  · rintro rfl; exact add_self_zero x

def transform {n : ℕ} (f : V n → ℤ) (a : V n) : ℤ := ∑ x, f x * χ a x

/-- The exact Walsh inversion identity, proved without division. -/
theorem inversion {n : ℕ} (f : V n → ℤ) (x : V n) :
    (∑ a : V n, transform f a * χ a x) = (Fintype.card (V n) : ℤ) * f x := by
  classical
  simp only [transform,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    (∑ y : V n, ∑ a : V n, f y * χ a y * χ a x)
        = ∑ y : V n, f y * (∑ a : V n, χ a (y+x)) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [← χ_mul, mul_assoc]
    _ = ∑ y : V n, f y * (if y=x then (Fintype.card (V n) : ℤ) else 0) := by
          simp only [sum_χ,add_eq_zero_iff]
    _ = (Fintype.card (V n) : ℤ) * f x := by
          simp [mul_ite, Finset.sum_ite_eq',mul_comm]

/-- The Walsh test is sufficient and necessary for the multiplicities
    to be one everywhere with a single extra at zero. -/
theorem balanced_projection_iff {n : ℕ} (f : V n → ℤ) :
    (∀ a, transform f a = if a=0 then (Fintype.card (V n) : ℤ)+1 else 1) ↔
    (∀ x, f x = 1 + if x=0 then 1 else 0) := by
  classical
  have hc : (Fintype.card (V n) : ℤ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  let g : V n → ℤ := fun x => 1 + if x=0 then 1 else 0
  have hg : ∀ a, transform g a = if a=0 then (Fintype.card (V n) : ℤ)+1 else 1 := by
    intro a
    unfold transform g
    simp only [add_mul,Finset.sum_add_distrib,one_mul,ite_mul,zero_mul]
    have hswap : ∀ x : V n, χ a x = χ x a := by
      intro x
      simp only [χ,dot,mul_comm]
    have hsum : (∑ x : V n, χ a x) = if a=0 then (Fintype.card (V n) : ℤ) else 0 := by
      simp_rw [hswap]
      exact sum_χ a
    have hz : χ a 0 = 1 := by simp [χ,dot,sign]
    rw [hsum]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,hz]
    split_ifs <;> ring
  constructor
  · intro hf x
    have h := inversion f x
    have h' := inversion g x
    have he : (∑ a : V n, transform f a * χ a x) = ∑ a : V n, transform g a * χ a x := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hf,hg]
    rw [h,h'] at he
    exact mul_left_cancel₀ hc he
  · intro hf a
    have he : f=g := funext hf
    rw [he,hg]

#print axioms balanced_projection_iff
end APNWalshProjection
