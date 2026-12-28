import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators
namespace APNQuadraticCriterion

variable {I : Type*} [Fintype I]

def wt (f : I → ZMod 2) : ℕ := ∑ i, if f i = 1 then 1 else 0
def common (f g : I → ZMod 2) : ℕ :=
  ∑ i, if f i = 1 ∧ g i = 1 then 1 else 0

theorem wt_add (f g : I → ZMod 2) :
    wt (f+g) + 2 * common f g = wt f + wt g := by
  classical
  rw [wt,common, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold wt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have a : f i = 0 ∨ f i = 1 := by
    have := ZMod.val_lt (f i)
    interval_cases h : (f i).val
    · left; exact (ZMod.val_eq_zero _).mp h
    · right; exact (ZMod.val_injective 2) (by rw [h]; decide)
  have b : g i = 0 ∨ g i = 1 := by
    have := ZMod.val_lt (g i)
    interval_cases h : (g i).val
    · left; exact (ZMod.val_eq_zero _).mp h
    · right; exact (ZMod.val_injective 2) (by rw [h]; decide)
  rcases a with ha|ha <;> rcases b with hb|hb <;> simp [Pi.add_apply,ha,hb] <;> decide

theorem quadratic_weight (f g : I → ZMod 2)
    (hf : wt f % 2 = 0) (hg : wt g % 2 = 0) :
    (wt (f+g)/2) % 2 = (wt f/2 + wt g/2 + common f g) % 2 := by
  have h := wt_add f g
  omega

theorem doubly_even_implies_orthogonal (f g : I → ZMod 2)
    (hf : wt f % 4 = 0) (hg : wt g % 4 = 0)
    (hs : wt (f+g) % 4 = 0) : common f g % 2 = 0 := by
  have h := wt_add f g
  omega

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Every nonzero additive character into ZMod 2 is balanced. -/
theorem balanced (χ : G →+ ZMod 2) (t : G) (ht : χ t = 1) :
    2 * wt (fun x => χ x) = Fintype.card G := by
  classical
  let u : G → ℕ := fun x => if χ x = 1 then 1 else 0
  let v : G → ℕ := fun x => if χ x = 0 then 1 else 0
  have h0 : ∀ x, χ x = 0 ∨ χ x = 1 := by
    intro x
    have hh := ZMod.val_lt (χ x)
    interval_cases h : (χ x).val
    · left; exact (ZMod.val_eq_zero _).mp h
    · right; exact (ZMod.val_injective 2) (by rw [h]; decide)
  have ht' : ∀ x, u (x+t) = v x := by
    intro x
    rcases h0 x with h|h <;> simp [u,v,map_add,ht,h] <;> decide
  have he : (∑ x, u x) = ∑ x, v x := by
    calc
      (∑ x, u x) = ∑ x, u (x+t) := by
        exact (Equiv.sum_comp (Equiv.addRight t) u).symm
      _ = ∑ x, v x := Finset.sum_congr rfl (fun x _ => ht' x)
  have hsum : (∑ x, u x) + (∑ x, v x) = Fintype.card G := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ x, (u x+v x)) = ∑ _ : G, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x _
        rcases h0 x with h|h <;> simp [u,v,h]
      _ = Fintype.card G := by simp
  change 2 * (∑ x, u x) = Fintype.card G
  omega

/-- The extra duplicated zero contributes no weight. If the projection of
an augmented graph covers every x once and zero twice, each nonzero
input character has weight exactly 2^(n-1), hence is doubly even for n>=3. -/
def augment (χ : G →+ ZMod 2) : Option G → ZMod 2
  | none => 0
  | some x => χ x

theorem augment_weight (χ : G →+ ZMod 2) :
    wt (augment χ) = wt (fun x => χ x) := by
  classical
  simp only [wt, Fintype.sum_option, augment, zero_ne_one, if_false, zero_add]
  rfl

theorem augment_doubly_even (χ : G →+ ZMod 2) (t : G) (ht : χ t = 1)
    (hcard : Fintype.card G % 8 = 0) :
    wt (augment χ) % 4 = 0 := by
  rw [augment_weight]
  have h := balanced χ t ht
  omega

#print axioms quadratic_weight
#print axioms doubly_even_implies_orthogonal
#print axioms augment_doubly_even
end APNQuadraticCriterion
