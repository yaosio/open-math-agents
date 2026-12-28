import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

namespace TT3Normalize
/-- Lexicographic edge number for distinct increasing vertices on four vertices. -/
def edge (i j : Fin 4) : Nat :=
  if i = 0 then j.val - 1 else if i = 1 then j.val + 1 else 5

def adj (m : Nat) (i j : Fin 4) : Bool :=
  if i < j then m.testBit (edge i j) else if j < i then !(m.testBit (edge j i)) else false

/-- (normalized mask, reverse globally?, permutation). The only normalized masks
are transitive 63, source over cycle 9, and mixed vertex plus cycle 57. -/
def witnesses : List (Nat × Bool × List Nat) := [
  (63, false, [3, 2, 1, 0]),
  (63, false, [3, 2, 0, 1]),
  (9, false, [0, 2, 1, 3]),
  (63, false, [3, 0, 2, 1]),
  (57, false, [0, 3, 2, 1]),
  (9, true, [0, 2, 3, 1]),
  (57, false, [1, 0, 3, 2]),
  (63, false, [0, 3, 2, 1]),
  (63, false, [3, 1, 2, 0]),
  (9, false, [0, 1, 2, 3]),
  (63, false, [3, 1, 0, 2]),
  (63, false, [3, 0, 1, 2]),
  (57, false, [0, 3, 1, 2]),
  (57, false, [2, 0, 3, 1]),
  (9, true, [0, 1, 3, 2]),
  (63, false, [0, 3, 1, 2]),
  (9, true, [1, 2, 3, 0]),
  (57, false, [1, 3, 2, 0]),
  (57, false, [2, 1, 3, 0]),
  (57, false, [1, 3, 0, 2]),
  (57, false, [3, 2, 1, 0]),
  (57, false, [3, 2, 0, 1]),
  (57, false, [2, 1, 0, 3]),
  (9, false, [1, 3, 2, 0]),
  (63, false, [1, 3, 2, 0]),
  (57, false, [0, 1, 3, 2]),
  (63, false, [1, 3, 0, 2]),
  (9, true, [0, 3, 1, 2]),
  (9, false, [0, 3, 2, 1]),
  (57, false, [2, 0, 1, 3]),
  (63, false, [1, 0, 3, 2]),
  (63, false, [0, 1, 3, 2]),
  (63, false, [2, 3, 1, 0]),
  (63, false, [2, 3, 0, 1]),
  (57, false, [0, 2, 3, 1]),
  (9, true, [0, 3, 2, 1]),
  (9, false, [0, 3, 1, 2]),
  (63, false, [2, 0, 3, 1]),
  (57, false, [1, 0, 2, 3]),
  (63, false, [0, 2, 3, 1]),
  (9, true, [1, 3, 2, 0]),
  (57, false, [1, 2, 3, 0]),
  (57, false, [2, 3, 1, 0]),
  (57, false, [2, 3, 0, 1]),
  (57, false, [3, 1, 2, 0]),
  (57, false, [1, 2, 0, 3]),
  (57, false, [3, 1, 0, 2]),
  (9, false, [1, 2, 3, 0]),
  (63, false, [2, 1, 3, 0]),
  (9, false, [0, 1, 3, 2]),
  (57, false, [0, 2, 1, 3]),
  (57, false, [3, 0, 2, 1]),
  (63, false, [2, 1, 0, 3]),
  (63, false, [2, 0, 1, 3]),
  (9, true, [0, 1, 2, 3]),
  (63, false, [0, 2, 1, 3]),
  (63, false, [1, 2, 3, 0]),
  (57, false, [0, 1, 2, 3]),
  (9, false, [0, 2, 3, 1]),
  (57, false, [3, 0, 1, 2]),
  (63, false, [1, 2, 0, 3]),
  (9, true, [0, 2, 1, 3]),
  (63, false, [1, 0, 2, 3]),
  (63, false, [0, 1, 2, 3])
]

def perm (w : Nat × Bool × List Nat) (i : Fin 4) : Fin 4 :=
  ⟨(w.2.2[i.val]?.getD 0) % 4, Nat.mod_lt _ (by decide)⟩

/-- A direct kernel-checkable finite relabeling certificate for the four-vertex
normalization used in the ordinary SAT coverage. No native_decide. -/
theorem normalize_four : ∀ m : Fin 64,
    let w := witnesses[m.val]?.getD (0,false,[])
    (w.1 = 63 ∨ w.1 = 9 ∨ w.1 = 57) ∧
    (∀ i j : Fin 4, perm w i = perm w j → i = j) ∧
    (∀ i j : Fin 4, i < j →
      Bool.xor (adj m.val (perm w i) (perm w j)) w.2.1 = adj w.1 i j) := by
  decide


def cyclic (m : Nat) (i j k : Fin 4) : Bool :=
  (adj m i j == adj m j k) && (adj m i j != adj m i k)

/-- The no-cycle test used by the 5,775 no-TT4-factor clauses is exact. -/
theorem no_cycle_four : ∀ m : Fin 64,
    (cyclic m.val 0 1 2 = false ∧ cyclic m.val 0 1 3 = false ∧
     cyclic m.val 0 2 3 = false ∧ cyclic m.val 1 2 3 = false) ↔
      (witnesses[m.val]?.getD (0,false,[])).1 = 63 := by
  decide

/-- Six transitive orientations and two cycle orientations on any fixed triple. -/
 theorem triple_noncycle (ab ac bc : Bool) :
    ¬ ((ab = bc) ∧ (ab ≠ ac)) ↔
      (ab = true ∧ ac = true ∧ bc = true) ∨
      (ab = true ∧ ac = true ∧ bc = false) ∨
      (ab = true ∧ ac = false ∧ bc = false) ∨
      (ab = false ∧ ac = true ∧ bc = true) ∨
      (ab = false ∧ ac = false ∧ bc = true) ∨
      (ab = false ∧ ac = false ∧ bc = false) := by
  cases ab <;> cases ac <;> cases bc <;> decide

end TT3Normalize
#print axioms TT3Normalize.normalize_four

#print axioms TT3Normalize.no_cycle_four
#print axioms TT3Normalize.triple_noncycle
