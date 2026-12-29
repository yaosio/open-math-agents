import OMAStatements.S_e_topp46_3d_orth_2bend
import Mathlib.Tactic
namespace PortCompatible
open OMA.S_e_topp46_3d_orth_2bend

def toward (p q : Point) (i : Fin 3) (positive : Bool) : Prop :=
  if positive then p i < q i else q i < p i

/-- Ignore the collision tests and keep just the route's local signed ports.
Every actual one-, two- or three-link route instantiates this predicate. -/
def uses (p q : Point) (i j : Fin 3) (a b : Bool) : Prop :=
  (i = j ∧ Along p q i ∧ toward p q i a ∧ toward q p j b) ∨
  (∃ c, Along p c i ∧ Along c q j ∧ i ≠ j ∧ toward p c i a ∧ toward q c j b) ∨
  (∃ c d k, Along p c i ∧ Along c d k ∧ Along d q j ∧ i ≠ k ∧ k ≠ j ∧
    toward p c i a ∧ toward q d j b)

def necessary (p q : Point) (i j : Fin 3) (a b : Bool) : Prop :=
  (i ≠ j → toward p q i a ∧ toward q p j b) ∧
  (i = j → (∃ k, k ≠ i ∧ p k = q k) ∧ (a ≠ b → toward p q i a))

theorem ports {p q : Point} {i j : Fin 3} {a b : Bool}
    (h : uses p q i j a b) : necessary p q i j a b := by
  rcases h with ⟨rfl,al,h1,h2⟩|⟨c,al,bl,ne,h1,h2⟩|⟨c,d,k,al,bl,cl,ne,n2,h1,h2⟩
  · have ex : ∃ k : Fin 3, k ≠ i := by fin_cases i <;> decide +kernel
    obtain ⟨k,hk⟩ := ex
    exact ⟨fun h => (h rfl).elim,fun _ => ⟨⟨k,hk,al.2 k hk⟩,fun _ => h1⟩⟩
  · refine ⟨fun _ => ⟨?_,?_⟩,fun h => (ne h).elim⟩
    · unfold toward at *
      rw [← bl.2 i ne]
      exact h1
    · unfold toward at *
      rw [al.2 j ne.symm]
      exact h2
  · constructor
    · intro diff
      have ci : c i = q i := (bl.2 i ne).trans (cl.2 i diff)
      have dj : p j = d j := (al.2 j diff.symm).trans (bl.2 j n2.symm)
      refine ⟨?_,?_⟩
      · unfold toward at *
        rw [ci] at h1
        exact h1
      · unfold toward at *
        rw [dj]
        exact h2
    · intro eq
      subst j
      refine ⟨?_,?_⟩
      · have ex : ∃ t : Fin 3, t ≠ i ∧ t ≠ k := by
          fin_cases i <;> fin_cases k <;> decide +kernel
        obtain ⟨t,ti,tk⟩ := ex
        exact ⟨t,ti,(al.2 t ti).trans ((bl.2 t tk).trans (cl.2 t ti))⟩
      · intro ab
        have mid := bl.2 i ne
        unfold toward at *
        cases a <;> cases b <;> simp_all
        all_goals omega

#print axioms ports
end PortCompatible
