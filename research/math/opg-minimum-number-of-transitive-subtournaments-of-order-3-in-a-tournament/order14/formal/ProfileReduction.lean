import Mathlib.Tactic

namespace TT3Profile
/-- The three K6 blocks may share exactly one edge. Let a,b,c be their
capacities with that edge forbidden, and A,B,C their unrestricted capacities.
At most one block may use the shared edge.
If they cannot supply ten triangles, either some forbidden-edge capacity
is below three, or all unrestricted capacities are below four. -/
theorem zero_cycle_branches (a b c A B C : ℕ)
    (hA : A+b+c < 10) (hB : a+B+c < 10) (hC : a+b+C < 10) :
    a < 3 ∨ b < 3 ∨ c < 3 ∨ (A < 4 ∧ B < 4 ∧ C < 4) := by
  omega

/-- With one omitted transversal, eleven local triangles would suffice.
Any failure either has low forbidden-edge capacity, no avoiding four-packing,
or two blocks without an unrestricted four-packing. Relabel the low block
or the remaining unrestricted block to the first group. -/
theorem one_cycle_branches (a b c A B C : ℕ)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (hA : A+b+c < 11) (hB : a+B+c < 11) (hC : a+b+C < 11) :
    a < 3 ∨ b < 3 ∨ c < 3 ∨ (a < 4 ∧ b < 4 ∧ c < 4) ∨
    (B < 4 ∧ C < 4) ∨ (A < 4 ∧ C < 4) ∨ (A < 4 ∧ B < 4) := by
  omega
end TT3Profile
#print axioms TT3Profile.zero_cycle_branches
#print axioms TT3Profile.one_cycle_branches
