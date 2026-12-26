import FiveCorridorDistinct
import FiveCorridorFree
import Mathlib.Tactic
namespace FiveCorridorResult
open FiveCorridorPattern FiveCorridorFamily FiveCorridorDistinct FiveCorridorFree FiveVoltageCorridor
  FiveRegister GenericFree

/-- For every order 3r+11, five pairwise different free orbits form a
four-edge corridor whose intermediate star depths can be chosen to
match any two prescribed endpoint depths. This solves a local
connection obstruction, not the global terminal assembly problem. -/
theorem corridor_exists (r:Nat):
    ∃ s:Fin 5→State (3*r+10), (∀ i,Free (s i))∧
      (∀ i j,i≠j→¬(F (3*r+10)).SameCycle (s i) (s j))∧
      (∀ a d₀ d₄:Fin 5,∃ d₁ d₂ d₃:Fin 5,
        Compatible a d₀ d₁ (s 0) (s 1)∧Compatible a d₁ d₂ (s 1) (s 2)∧
        Compatible a d₂ d₃ (s 2) (s 3)∧Compatible a d₃ d₄ (s 3) (s 4)):=by
  refine ⟨fun i=>S r (P r i),?_,?_,?_⟩
  · intro i;exact all_free r _ (P_mem r i)
  · intro i j h;exact distinct r i j h
  · intro a d₀ d₄
    exact any_depths r a d₀ d₄
end FiveCorridorResult
#print axioms FiveCorridorResult.corridor_exists
