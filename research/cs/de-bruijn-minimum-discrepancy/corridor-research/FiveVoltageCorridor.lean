import GenericTerminal
import Mathlib.Tactic
namespace FiveVoltageCorridor
open Equiv Equiv.Perm GenericRegister GenericReservoirStar
set_option maxHeartbeats 0

/-- A nontrivial orbit contact with its relative star-depth change. -/
def Voltage {n:Nat} (s t:State n 4) (v:Fin 5):Prop:=
  ∃ x y:State n 4,(F n 4).SameCycle s x ∧ (F n 4).SameCycle t y ∧
    (∀ j,j≠0→x j=y j) ∧ y 0-x 0=v

/-- For any common anchor and starting depth, a contact realizes the
corresponding depth change, by translating both endpoint words. -/
theorem voltage_contact {n:Nat} {s t:State n 4} {v:Fin 5}
    (h:Voltage s t v) (anchor depth:Fin 5):
    ∃ x y:State n 4,(F n 4).SameCycle s x ∧ (F n 4).SameCycle t y ∧
      (∀ j,j≠0→x j=y j) ∧
      ∀ b,star anchor (depth+v) b=star anchor depth b+
        token b (x 0+1)-token b (y 0+1):=by
  obtain ⟨x,y,hx,hy,ht,hv⟩:=h
  let q:=depth-(x 0+1)
  let u:=translate x q
  let w:=translate y q
  have E:u 0+1=depth:=by dsimp [u,translate,q];abel
  have H:w 0+1=depth+v:=by
    dsimp [w,translate,q]
    rw [←hv];abel
  refine ⟨u,w,hx.trans (translate_cycle x q),hy.trans (translate_cycle y q),?_,?_⟩
  · intro j hj
    dsimp [u,w,translate];rw [ht j hj]
  · intro b;rw [E,H];unfold GenericReservoirStar.star;abel

/-- Four independent two-choice contacts of voltages 2 and 3 achieve
every relative depth over five symbols. This is a finite algebraic
identity, not a claim about existence of the corridor itself. -/
theorem four_choices (a b:Fin 5):
    ∃ v₁ v₂ v₃ v₄:Fin 5,
      (v₁=2∨v₁=3)∧(v₂=2∨v₂=3)∧(v₃=2∨v₃=3)∧(v₄=2∨v₄=3)∧
      a+v₁+v₂+v₃+v₄=b :=by
  have E:∃ v₁ v₂ v₃ v₄:Fin 5,
      (v₁=2∨v₁=3)∧(v₂=2∨v₂=3)∧(v₃=2∨v₃=3)∧(v₄=2∨v₄=3)∧
      v₁+v₂+v₃+v₄=b-a:=by
    generalize b-a=d
    fin_cases d
    · exact ⟨2,2,3,3,Or.inl rfl,Or.inl rfl,Or.inr rfl,Or.inr rfl,by decide⟩
    · exact ⟨2,3,3,3,Or.inl rfl,Or.inr rfl,Or.inr rfl,Or.inr rfl,by decide⟩
    · exact ⟨3,3,3,3,Or.inr rfl,Or.inr rfl,Or.inr rfl,Or.inr rfl,by decide⟩
    · exact ⟨2,2,2,2,Or.inl rfl,Or.inl rfl,Or.inl rfl,Or.inl rfl,by decide⟩
    · exact ⟨2,2,2,3,Or.inl rfl,Or.inl rfl,Or.inl rfl,Or.inr rfl,by decide⟩
  obtain ⟨v,u,w,z,H1,H2,H3,H4,H⟩:=E
  refine ⟨v,u,w,z,H1,H2,H3,H4,?_⟩
  calc
    a+v+u+w+z=a+(v+u+w+z):=by abel
    _=b:=by rw [H];abel

def Compatible {n:Nat} (anchor depth depth':Fin 5) (s t:State n 4):Prop:=
  ∃ x y:State n 4,(F n 4).SameCycle s x ∧ (F n 4).SameCycle t y ∧
    (∀ j,j≠0→x j=y j) ∧
    ∀ b,star anchor depth' b=star anchor depth b+
      token b (x 0+1)-token b (y 0+1)

/-- A four-edge corridor of dual-voltage contacts allows any prescribed
end depths, using one color per intermediate orbit. If the five orbits
are distinct and free, these colors are simultaneously safe and can
be used in the numbered join theorem. -/
theorem corridor {n:Nat} (s₀ s₁ s₂ s₃ s₄:State n 4)
    (h₁:Voltage s₀ s₁ 2∧Voltage s₀ s₁ 3)
    (h₂:Voltage s₁ s₂ 2∧Voltage s₁ s₂ 3)
    (h₃:Voltage s₂ s₃ 2∧Voltage s₂ s₃ 3)
    (h₄:Voltage s₃ s₄ 2∧Voltage s₃ s₄ 3)
    (a d₀ d₄:Fin 5):
    ∃ d₁ d₂ d₃:Fin 5,
      Compatible a d₀ d₁ s₀ s₁ ∧ Compatible a d₁ d₂ s₁ s₂ ∧
      Compatible a d₂ d₃ s₂ s₃ ∧ Compatible a d₃ d₄ s₃ s₄ :=by
  obtain ⟨v₁,v₂,v₃,v₄,H1,H2,H3,H4,E⟩:=four_choices d₀ d₄
  have choose {s t:State n 4} {v:Fin 5}
      (h:Voltage s t 2∧Voltage s t 3) (hv:v=2∨v=3) (d:Fin 5):
      Compatible a d (d+v) s t:=by
    rcases hv with rfl|rfl
    · exact voltage_contact h.1 a d
    · exact voltage_contact h.2 a d
  refine ⟨d₀+v₁,d₀+v₁+v₂,d₀+v₁+v₂+v₃,
    choose h₁ H1 _,choose h₂ H2 _,choose h₃ H3 _,?_⟩
  rw [←E]
  exact choose h₄ H4 _
end FiveVoltageCorridor
#print axioms FiveVoltageCorridor.voltage_contact
#print axioms FiveVoltageCorridor.corridor
