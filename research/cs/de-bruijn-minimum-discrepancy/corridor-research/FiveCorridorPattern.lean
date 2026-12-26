import FiveVoltageCorridor
import Mathlib.Tactic
namespace FiveCorridorPattern
set_option maxHeartbeats 0

abbrev L:=List (Fin 5)
def Z (r:Nat):L:=List.replicate r 0
def B (r:Nat):L:=Z r++[0,0,3]
def A (r:Nat):L:=[0,0]++B r
def D (r:Nat):L:=Z r++[3,2,3]
def C (r:Nat):L:=B r++[2,3]
def E (r:Nat):L:=D r++[2,3]

def p₀ (r:Nat):L:=A r++B r++B r
def p₁ (r:Nat):L:=C r++B r++B r
def p₂ (r:Nat):L:=C r++D r++B r
def p₃ (r:Nat):L:=C r++D r++D r
def p₄ (r:Nat):L:=E r++D r++D r

/-- The list-level twisted difference relation: change a consecutive
zero pair to (-v,v), up to cyclic rotation of the output. -/
def Cyclic (x y:L):Prop:=∃ a b:L,x=a++b∧y=b++a
def DeltaVoltage (x y:L) (v:Fin 5):Prop:=
    ∃ pre suf:L,x=pre++[0,0]++suf∧Cyclic (pre++[-v,v]++suf) y

theorem rot_self (x:L):Cyclic x x:=⟨[],x,by simp,by simp⟩

theorem zeros_comm (r:Nat):([0,0]:L)++Z r=Z r++[0,0]:=by
  unfold Z
  change List.replicate 2 (0:Fin 5)++List.replicate r 0=List.replicate r 0++List.replicate 2 0
  rw [←List.replicate_add,←List.replicate_add,Nat.add_comm]

theorem C_eq (r:Nat):C r=[0,0]++D r:=by
  unfold C B D
  rw [←List.append_assoc ([0,0]:L) (Z r) [3,2,3],zeros_comm]
  simp [List.append_assoc]

theorem A_split (r:Nat):A r=(Z r++[0,0])++[0,0]++[3]:=by
  unfold A B
  rw [←List.append_assoc,zeros_comm]
  simp [List.append_assoc]

theorem C_split (r:Nat):C r=Z r++[0,0]++[3,2,3]:=by simp [C,B,List.append_assoc]

theorem edge2₁ (r:Nat):DeltaVoltage (p₀ r) (p₁ r) 2:=by
  refine ⟨Z r++[0,0],[3]++B r++B r,?_,?_⟩
  · simp [p₀,A_split,List.append_assoc]
  · have H:([-(2:Fin 5),2]:L)=[3,2]:=by decide
    rw [H]
    convert rot_self (p₁ r) using 1
    simp [p₁,C_split,List.append_assoc]

theorem edge2₂ (r:Nat):DeltaVoltage (p₁ r) (p₂ r) 2:=by
  refine ⟨C r++Z r,[3]++B r,?_,?_⟩
  · simp [p₁,B,List.append_assoc]
  · have H:([-(2:Fin 5),2]:L)=[3,2]:=by decide
    rw [H]
    convert rot_self (p₂ r) using 1
    simp [p₂,D,List.append_assoc]

theorem edge2₃ (r:Nat):DeltaVoltage (p₂ r) (p₃ r) 2:=by
  refine ⟨C r++D r++Z r,[3],?_,?_⟩
  · simp [p₂,B,List.append_assoc]
  · have H:([-(2:Fin 5),2]:L)=[3,2]:=by decide
    rw [H]
    convert rot_self (p₃ r) using 1
    simp [p₃,D,List.append_assoc]

theorem edge2₄ (r:Nat):DeltaVoltage (p₃ r) (p₄ r) 2:=by
  refine ⟨Z r,[3,2,3]++D r++D r,?_,?_⟩
  · simp [p₃,C_split,List.append_assoc]
  · have H:([-(2:Fin 5),2]:L)=[3,2]:=by decide
    rw [H]
    convert rot_self (p₄ r) using 1
    simp [p₄,E,D,List.append_assoc]

theorem edge3₁ (r:Nat):DeltaVoltage (p₀ r) (p₁ r) 3:=by
  refine ⟨[],B r++B r++B r,by simp [p₀,A,List.append_assoc],?_⟩
  exact ⟨[2,3]++B r++B r,B r,by simp [List.append_assoc,show -(3:Fin 5)=2 by decide],by simp [p₁,C,List.append_assoc]⟩

theorem edge3₂ (r:Nat):DeltaVoltage (p₁ r) (p₂ r) 3:=by
  refine ⟨[],D r++B r++B r,by simp [p₁,C_eq,List.append_assoc],?_⟩
  exact ⟨[2,3]++D r++B r,B r,by simp [List.append_assoc,show -(3:Fin 5)=2 by decide],by simp [p₂,C,List.append_assoc]⟩

theorem edge3₃ (r:Nat):DeltaVoltage (p₂ r) (p₃ r) 3:=by
  refine ⟨[],D r++D r++B r,by simp [p₂,C_eq,List.append_assoc],?_⟩
  exact ⟨[2,3]++D r++D r,B r,by simp [List.append_assoc,show -(3:Fin 5)=2 by decide],by simp [p₃,C,List.append_assoc]⟩

theorem edge3₄ (r:Nat):DeltaVoltage (p₃ r) (p₄ r) 3:=by
  refine ⟨[],D r++D r++D r,by simp [p₃,C_eq,List.append_assoc],?_⟩
  exact ⟨[2,3]++D r++D r,D r,by simp [List.append_assoc,show -(3:Fin 5)=2 by decide],by simp [p₄,E,List.append_assoc]⟩

theorem lengths (r:Nat):∀ p∈[p₀ r,p₁ r,p₂ r,p₃ r,p₄ r],p.length=3*r+11:=by
  intro p h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [p₀,p₁,p₂,p₃,p₄,A,B,C,D,E,Z] <;> omega

end FiveCorridorPattern
#print axioms FiveCorridorPattern.edge2₁
#print axioms FiveCorridorPattern.edge3₄
