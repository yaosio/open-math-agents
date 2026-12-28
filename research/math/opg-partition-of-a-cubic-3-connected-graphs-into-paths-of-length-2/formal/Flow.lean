import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace PoleFlow
open Finset
open scoped BigOperators
abbrev R := ZMod 3

/-- Discrete divergence for a finite collection of oriented edge variables. -/
def divergence {V E : Type} [Fintype E] (inc : V → E → R) (f : E → R) (v : V) : R :=
  ∑ e, inc v e * f e

/-- If unit charges can be routed from each vertex to a root, then every
zero-total charge assignment has a flow. A spanning tree supplies the routes. -/
theorem solve_of_routes {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (inc : V → E → R) (root : V) (charge : V → R)
    (total : ∑ v, charge v = 0)
    (route : ∀ v : V, ∃ f : E → R, ∀ w : V,
       divergence inc f w = (if w = v then 1 else 0) - (if w = root then 1 else 0)) :
    ∃ f : E → R, ∀ w : V, divergence inc f w = charge w := by
  classical
  choose f hf using route
  refine ⟨fun e => ∑ v, charge v * f v e, ?_⟩
  intro w
  unfold divergence
  calc
    ∑ e, inc w e * (∑ v, charge v * f v e) =
      ∑ v, charge v * (∑ e, inc w e * f v e) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v hv
        apply Finset.sum_congr rfl
        intro e he
        ring
    _ = ∑ v, charge v * ((if w = v then 1 else 0) - (if w = root then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [← divergence, hf]
    _ = charge w := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      by_cases h : w = root
      · simp [eq_comm, h, total]
      · simp [eq_comm, Ne.symm h]

/-- At a nonfull vertex with one zero port and one already assigned trit, the
third value is uniquely forced by balance. This is the local condition used
when the unused cotree edges form a matching. -/
theorem zero_port_completion (r a : R) : ∃! b : R, 0+a+b=r := by
  refine ⟨r-a, by ring, ?_⟩
  intro b hb
  linear_combination hb

/-- Complementary boundary values on a crossing edge sum to zero. -/
theorem complementary (a : R) : a + (-a) = 0 := add_neg_cancel a

end PoleFlow
#print axioms PoleFlow.solve_of_routes
#print axioms PoleFlow.zero_port_completion
#print axioms PoleFlow.complementary
