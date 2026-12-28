import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose

namespace SignedColour

/-- A state of an antipodal pair. `single` records equal colours;
`double m b` records the missing colour and the orientation bit. -/
inductive PairColour where
  | single (c : Fin 3)
  | double (m : Fin 3) (b : Bool)
  deriving DecidableEq

def PairColour.at : PairColour → Bool → Fin 3
  | .single c, _ => c
  | .double m b, s => if b != s then m + 2 else m + 1

def Compatible (p q : PairColour) (twist : Bool) : Prop :=
  ∀ s : Bool, p.at s ≠ q.at (s != twist)

def QuotientCompatible : PairColour → PairColour → Bool → Prop
  | .single c, .single d, _ => c ≠ d
  | .single c, .double m _, _ => c = m
  | .double m _, .single c, _ => c = m
  | .double m b, .double n d, s => (b != d) = (s != (m == n))

/-- The six unordered pair-types and parity constraints are exact. -/
theorem compatible_iff (p q : PairColour) (s : Bool) :
    Compatible p q s ↔ QuotientCompatible p q s := by
  cases p with
  | single c =>
    cases q with
    | single d =>
      fin_cases c <;> fin_cases d <;> cases s <;> simp [Compatible, QuotientCompatible, PairColour.at]
    | double n d =>
      fin_cases c <;> fin_cases n <;> cases d <;> cases s <;> simp [Compatible, QuotientCompatible, PairColour.at, Bool.forall_bool] <;> decide
  | double m b =>
    cases q with
    | single c =>
      fin_cases m <;> fin_cases c <;> cases b <;> cases s <;> simp [Compatible, QuotientCompatible, PairColour.at, Bool.forall_bool] <;> decide
    | double n d =>
      fin_cases m <;> fin_cases n <;> cases b <;> cases d <;> cases s <;> simp [Compatible, QuotientCompatible, PairColour.at, Bool.forall_bool] <;> decide

/-- Every pair of colours has an encoding. -/
theorem encode (a b : Fin 3) : ∃ p : PairColour, p.at false = a ∧ p.at true = b := by
  fin_cases a <;> fin_cases b
  · exact ⟨.single 0, by decide, by decide⟩
  · exact ⟨.double 2 false, by decide, by decide⟩
  · exact ⟨.double 1 true, by decide, by decide⟩
  · exact ⟨.double 2 true, by decide, by decide⟩
  · exact ⟨.single 1, by decide, by decide⟩
  · exact ⟨.double 0 false, by decide, by decide⟩
  · exact ⟨.double 1 false, by decide, by decide⟩
  · exact ⟨.double 0 true, by decide, by decide⟩
  · exact ⟨.single 2, by decide, by decide⟩

/-- A signed graph's two-fold lift is 3-colourable exactly when its pair-type
and orientation constraints are feasible. No antipodal symmetry assumption. -/
theorem lift_iff {V : Type*} (Edge : V → V → Bool → Prop) :
    (∃ c : V → Bool → Fin 3, ∀ i j s, Edge i j s → ∀ t, c i t ≠ c j (t != s)) ↔
    ∃ p : V → PairColour, ∀ i j s, Edge i j s → QuotientCompatible (p i) (p j) s := by
  constructor
  · rintro ⟨c, hc⟩
    choose p hp using fun i => encode (c i false) (c i true)
    refine ⟨p, ?_⟩
    intro i j s h
    apply (compatible_iff _ _ _).mp
    intro t
    have hi : ∀ u : Bool, (p i).at u = c i u := by intro u; cases u <;> simp_all
    have hj : ∀ u : Bool, (p j).at u = c j u := by intro u; cases u <;> simp_all
    rw [hi, hj]
    exact hc i j s h t
  · rintro ⟨p, hp⟩
    exact ⟨fun i => (p i).at, fun i j s h => (compatible_iff _ _ _).mpr (hp i j s h)⟩

#print axioms compatible_iff
#print axioms encode
#print axioms lift_iff
end SignedColour
