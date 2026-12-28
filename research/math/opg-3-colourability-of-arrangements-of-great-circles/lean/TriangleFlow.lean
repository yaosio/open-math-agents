import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
namespace SignedColour

def bit (b : Bool) : Fin 3 := if b then 1 else 0

def flow (b : Bool) : Fin 3 := if b then 2 else 1

/-- In a directed facial triangle a nowhere-zero ternary flow forces all
three edge direction bits to agree. This permits exact variable contraction. -/
theorem triangle_contract (a b c : Bool) :
    flow a + flow b + flow c = 0 ↔ a = b ∧ b = c := by
  cases a <;> cases b <;> cases c <;> decide

/-- A facial quadrilateral needs precisely two flipped edges. -/
theorem quad_balance (a b c d : Bool) :
    flow a + flow b + flow c + flow d = 0 ↔
      a.toNat + b.toNat + c.toNat + d.toNat = 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- For each edge, the flow is the signed unit associated to its bit. -/
theorem flow_formula (a : Bool) : flow a = 1 + bit a := by
  cases a <;> decide

#print axioms triangle_contract
#print axioms quad_balance
#print axioms flow_formula
end SignedColour
