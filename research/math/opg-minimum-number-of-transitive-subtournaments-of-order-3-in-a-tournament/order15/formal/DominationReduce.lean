import Mathlib.Tactic

namespace TT3Domination
/-- Three successive maximum-outdegree choices leave at most one vertex.
The combinatorial choice of a transitive triple is proved separately. -/
theorem greedy_fifteen (u v w : ℕ)
    (h₁ : 2*u + 1 ≤ 15) (h₂ : 2*v + 1 ≤ u) (h₃ : 2*w + 1 ≤ v) :
    w ≤ 1 := by omega

/-- Low K7 baseline capacities need both types of uniform neighbors;
at most one of a type in total prevents two low blocks. -/
theorem atMostOneLow (a b c : ℕ) (x y z : ℕ) (u v w : ℕ)
    (ha : a ≤ 3 → 1 ≤ x ∧ 1 ≤ u)
    (hb : b ≤ 3 → 1 ≤ y ∧ 1 ≤ v)
    (hc : c ≤ 3 → 1 ≤ z ∧ 1 ≤ w)
    (h : x+y+z ≤ 1 ∨ u+v+w ≤ 1) :
    ¬ (a ≤ 3 ∧ b ≤ 3) ∧ ¬ (a ≤ 3 ∧ c ≤ 3) ∧ ¬ (b ≤ 3 ∧ c ≤ 3) := by
  omega

theorem noVeryLow (a b c : ℕ) (x y z : ℕ) (u v w : ℕ)
    (ha : a ≤ 2 → 2 ≤ x ∧ 2 ≤ u)
    (hb : b ≤ 2 → 2 ≤ y ∧ 2 ≤ v)
    (hc : c ≤ 2 → 2 ≤ z ∧ 2 ≤ w)
    (h : x+y+z ≤ 1 ∨ u+v+w ≤ 1) :
    3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c := by omega

/-- The strengthened transitive domination argument reduces to an odd
number (35) of two classes that would have to be equinumerous. -/
theorem parity_obstruction (n₀ n₁ n₂ n₃ : ℕ)
    (h0 : n₀+n₁+n₂+n₃=140)
    (h1 : n₁+2*n₂+3*n₃=210)
    (h2 : n₂+3*n₃=105)
    (h3 : n₀=n₃) : False := by omega

end TT3Domination
#print axioms TT3Domination.greedy_fifteen
#print axioms TT3Domination.atMostOneLow
#print axioms TT3Domination.noVeryLow
#print axioms TT3Domination.parity_obstruction
