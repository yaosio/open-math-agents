import Mathlib.Tactic
namespace ForcedFiveNeighbors

def AvoidsPair (w : List (Fin 5)) : Prop :=
  ∃ a : Fin 5, ∀ x ∈ w, x ≠ a ∧ x ≠ a+1

/-- A one-coordinate edit of a two-block word 0^u 3^v has a phase
    (either the original word or the phase obtained by shifting the first
    block and incrementing it) missing adjacent letters. Hence it is
    forced uniform in the five-letter reservoir with adjacent lower 2. -/
theorem edited_blocks (u v : List (Fin 5)) (c : Fin 5)
    (hu : ∀ x ∈ u, x=0 ∨ x=c)
    (hv : ∀ x ∈ v, x=3 ∨ x=c)
    (one : (∀ x∈u,x=0) ∨ (∀ x∈v,x=3)) :
    AvoidsPair (u++v) ∨ AvoidsPair (v++u.map (·+1)) := by
  have H : ∀ x ∈ u++v, x=0 ∨ x=3 ∨ x=c := by
    intro x hx
    rcases List.mem_append.mp hx with a|b
    · rcases hu x a with e|e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
    · exact Or.inr (hv x b)
  by_cases hc : c=1 ∨ c=2
  · right
    refine ⟨4, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with a|b
    · have h := hv x a
      fin_cases x <;> fin_cases c <;> simp_all
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp b
      have h := hu y hy
      fin_cases y <;> fin_cases c <;> simp_all
  · left
    refine ⟨1, ?_⟩
    intro x hx
    have h := H x hx
    fin_cases x <;> fin_cases c <;> simp_all
end ForcedFiveNeighbors
#print axioms ForcedFiveNeighbors.edited_blocks
