import Mathlib.Tactic
namespace ForcedProfileFive

def phase (w : List (Fin 5)) (j : Nat) : List (Fin 5) :=
  w.drop j ++ (w.take j).map (·+1)

theorem inc_mem (w : List (Fin 5)) (a : Fin 5) :
    a ∈ w.map (·+1) ↔ a-1 ∈ w := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨x,hx,e⟩
    have E : x=a-1 := by rw [←e];simp
    rwa [←E]
  · intro h
    exact ⟨a-1,h,by simp⟩

/-- At a cut, the adjacent pair a,a+1 disappears exactly when a was
    absent altogether, every a+1 is before the cut, and every a-1 after. -/
theorem phase_misses (w : List (Fin 5)) (j : Nat) (a : Fin 5) :
    (a ∉ phase w j ∧ a+1 ∉ phase w j) ↔
      a ∉ w ∧ a-1 ∉ w.take j ∧ a+1 ∉ w.drop j := by
  unfold phase
  simp only [List.mem_append,not_or,inc_mem,add_sub_cancel_right]
  have hw : a∉w ↔ a∉w.take j ∧ a∉w.drop j := by
    conv_lhs => rw [←List.take_append_drop j w]
    simp only [List.mem_append,not_or]
  rw [hw]
  tauto

def before (w : List (Fin 5)) (x y : Fin 5) : Prop :=
  ∃ u v, w=u++v ∧ y∉u ∧ x∉v

/-- One representative suffices: no enumeration of increment-register
    phases is needed to decide whether an adjacent pair can be absent. -/
theorem some_phase_misses (w : List (Fin 5)) :
    (∃ j a, j≤w.length ∧ a∉phase w j ∧ a+1∉phase w j) ↔
      ∃ a, a∉w ∧ before w (a+1) (a-1) := by
  constructor
  · rintro ⟨j,a,_,h⟩
    obtain ⟨h0,h1,h2⟩ := (phase_misses w j a).mp h
    exact ⟨a,h0,w.take j,w.drop j,(List.take_append_drop j w).symm,h1,h2⟩
  · rintro ⟨a,h,u,v,rfl,h1,h2⟩
    refine ⟨u.length,a,by simp,?_⟩
    apply (phase_misses _ _ _).mpr
    refine ⟨h,?_,?_⟩
    · simpa using h1
    · simpa using h2
end ForcedProfileFive
#print axioms ForcedProfileFive.inc_mem
#print axioms ForcedProfileFive.phase_misses
#print axioms ForcedProfileFive.some_phase_misses
