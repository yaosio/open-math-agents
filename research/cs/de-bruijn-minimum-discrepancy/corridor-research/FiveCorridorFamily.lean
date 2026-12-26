import FiveCorridorBridge
import Mathlib.Tactic
namespace FiveCorridorFamily
open FiveCorridorPattern FiveCorridorBridge FiveVoltageCorridor FiveRegister FiveDelta
set_option maxHeartbeats 0

theorem sums (r:Nat):∀ p∈[p₀ r,p₁ r,p₂ r,p₃ r,p₄ r],p.sum=(-1:Fin 5):=by
  intro p h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    simp [p₀,p₁,p₂,p₃,p₄,A,B,C,D,E,Z,List.sum_append,List.sum_replicate] <;> decide

def S (r:Nat) (p:L):State (3*r+10):=fromList p

theorem delta_S (r:Nat) (p:L) (hp:p∈[p₀ r,p₁ r,p₂ r,p₃ r,p₄ r]):
    List.ofFn (delta (S r p))=p:=by
  apply delta_from
  · have H:=lengths r p hp
    omega
  · exact sums r p hp

theorem edge {r:Nat} {p q:L} {v:Fin 5}
    (hp:p∈[p₀ r,p₁ r,p₂ r,p₃ r,p₄ r])
    (hq:q∈[p₀ r,p₁ r,p₂ r,p₃ r,p₄ r])
    (h:DeltaVoltage p q v):Voltage (S r p) (S r q) v:=by
  apply voltage_of_lists (by omega)
  · rw [delta_S r p hp];exact sums r p hp
  · rw [delta_S r p hp,delta_S r q hq];exact h

theorem all_contacts (r:Nat):
    (Voltage (S r (p₀ r)) (S r (p₁ r)) 2∧Voltage (S r (p₀ r)) (S r (p₁ r)) 3)∧
    (Voltage (S r (p₁ r)) (S r (p₂ r)) 2∧Voltage (S r (p₁ r)) (S r (p₂ r)) 3)∧
    (Voltage (S r (p₂ r)) (S r (p₃ r)) 2∧Voltage (S r (p₂ r)) (S r (p₃ r)) 3)∧
    (Voltage (S r (p₃ r)) (S r (p₄ r)) 2∧Voltage (S r (p₃ r)) (S r (p₄ r)) 3):=by
  refine ⟨⟨edge (by simp) (by simp) (edge2₁ r),edge (by simp) (by simp) (edge3₁ r)⟩,
    ⟨edge (by simp) (by simp) (edge2₂ r),edge (by simp) (by simp) (edge3₂ r)⟩,
    ⟨edge (by simp) (by simp) (edge2₃ r),edge (by simp) (by simp) (edge3₃ r)⟩,
    ⟨edge (by simp) (by simp) (edge2₄ r),edge (by simp) (by simp) (edge3₄ r)⟩⟩

theorem any_depths (r:Nat) (a d₀ d₄:Fin 5):
    ∃ d₁ d₂ d₃:Fin 5,
      Compatible a d₀ d₁ (S r (p₀ r)) (S r (p₁ r))∧
      Compatible a d₁ d₂ (S r (p₁ r)) (S r (p₂ r))∧
      Compatible a d₂ d₃ (S r (p₂ r)) (S r (p₃ r))∧
      Compatible a d₃ d₄ (S r (p₃ r)) (S r (p₄ r)):=by
  obtain ⟨H1,H2,H3,H4⟩:=all_contacts r
  exact corridor _ _ _ _ _ H1 H2 H3 H4 a d₀ d₄

end FiveCorridorFamily
#print axioms FiveCorridorFamily.any_depths
