import Mathlib.Tactic
namespace GcdLoop

/-- The exact witness inequality used in the published H1 reduction. -/
def Witness (N S D : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ N * (S*b % D + 6*b) < D

/-- An addition does not change any modular witness. -/
theorem witness_add {N S D : ℕ} (h : Witness N S D) :
    Witness N (S+D) D := by
  obtain ⟨b,hb,h⟩ := h
  refine ⟨b,hb,?_⟩
  rw [Nat.add_mul, Nat.add_mul_mod_self_left]
  exact h

/-- When the accumulated denominator is multiplied by a positive factor,
scale the witness by the same factor. The strict inequality is preserved. -/
theorem witness_div {N S D g : ℕ} (hg : 0 < g) (h : Witness N S D) :
    Witness N S (g*D) := by
  obtain ⟨b,hb,h⟩ := h
  refine ⟨g*b, Nat.mul_pos hg hb,?_⟩
  rw [show S*(g*b) = g*(S*b) by ring, Nat.mul_mod_mul_left]
  have e : N * (g*(S*b % D)+6*(g*b)) = g*(N*(S*b % D+6*b)) := by ring
  rw [e]
  exact Nat.mul_lt_mul_of_pos_left h hg

/-- A certificate at the largest N proves the inequality for all smaller N. -/
theorem witness_mono {N M S D : ℕ} (hNM : N ≤ M) (h : Witness M S D) :
    Witness N S D := by
  obtain ⟨b,hb,hh⟩ := h
  exact ⟨b,hb,lt_of_le_of_lt (Nat.mul_le_mul_right _ hNM) hh⟩

end GcdLoop
#print axioms GcdLoop.witness_add
#print axioms GcdLoop.witness_div
#print axioms GcdLoop.witness_mono

namespace GcdLoop
/-- The transport (S,D) representing A ↦ (A+nS)/D composes associatively.
This is the algebra behind balanced product-tree accumulation. -/
def compose (x y : ℕ × ℕ) : ℕ × ℕ :=
  (x.1+x.2*y.1,x.2*y.2)

theorem compose_assoc (x y z : ℕ × ℕ) :
    compose (compose x y) z = compose x (compose y z) := by
  rcases x with ⟨s,d⟩; rcases y with ⟨u,v⟩; rcases z with ⟨t,p⟩
  unfold compose
  congr 1 <;> ring

theorem compose_transport (n a b c s d u v : ℕ)
    (h1 : d*b=a+n*s) (h2 : v*c=b+n*u) :
    (d*v)*c=a+n*(s+d*u) := by
  calc
    _ = d*(v*c) := by ring
    _ = d*(b+n*u) := by rw [h2]
    _ = (d*b)+n*(d*u) := by ring
    _ = _ := by rw [h1]; ring

end GcdLoop
#print axioms GcdLoop.compose_assoc
#print axioms GcdLoop.compose_transport
