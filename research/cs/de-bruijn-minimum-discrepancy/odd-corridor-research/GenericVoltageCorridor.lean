import GenericTerminal
import Mathlib.Tactic
namespace GenericVoltageCorridor
open Equiv Equiv.Perm GenericRegister GenericReservoirStar
set_option maxHeartbeats 0
variable {n K:Nat}
def Voltage (s t:State n K) (v:Fin (K+1)):Prop:=
  ∃ x y:State n K,(F n K).SameCycle s x ∧ (F n K).SameCycle t y ∧
    (∀ j,j≠0→x j=y j) ∧ y 0-x 0=v

theorem voltage_contact {s t:State n K} {v:Fin (K+1)}
    (h:Voltage s t v) (anchor depth:Fin (K+1)):
    ∃ x y:State n K,(F n K).SameCycle s x ∧ (F n K).SameCycle t y ∧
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

def Compatible (anchor depth depth':Fin (K+1)) (s t:State n K):Prop:=
  ∃ x y:State n K,(F n K).SameCycle s x ∧ (F n K).SameCycle t y ∧
    (∀ j,j≠0→x j=y j) ∧
    ∀ b,star anchor depth' b=star anchor depth b+
      token b (x 0+1)-token b (y 0+1)

/-- In a cyclic alphabet of odd size, K opposite choices ±a with
2a=1 attain every depth in Fin(K+1). -/
theorem all_depths (a d₀ dK:Fin (K+1)) (ha:a+a=1):
    ∃ d:Nat→Fin (K+1),d 0=d₀∧d K=dK∧
      ∀ i<K,d (i+1)=d i+a∨d (i+1)=d i-a:=by
  let t:Nat:=(dK-d₀+K•a).val
  have ht:t≤K:=by have H: t<K+1:=(dK-d₀+K•a).isLt;omega
  let d:Nat→Fin (K+1):=fun i=>d₀-i•a+min i t•(1:Fin (K+1))
  refine ⟨d,by simp [d],?_,?_⟩
  · unfold d
    rw [min_eq_right ht]
    have E:t•(1:Fin (K+1))=dK-d₀+K•a:=by
      have H (v:Nat) (hv:v<K+1): v•(1:Fin (K+1))=⟨v,hv⟩:=by
        induction v with
        | zero=>rfl
        | succ v ih=>
          rw [succ_nsmul,ih (by omega)]
          apply Fin.ext
          have h1:1<K+1:=by omega
          simp [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt hv]
      exact H t (by omega)

    rw [E];abel
  · intro i hi
    by_cases E:i<t
    · left
      unfold d
      rw [min_eq_left (by omega:i+1≤t),min_eq_left E.le,add_nsmul,add_nsmul,one_nsmul,one_nsmul,←ha]
      abel
    · right
      unfold d
      rw [min_eq_right (by omega : t ≤ i+1),min_eq_right (by omega : t ≤ i),add_nsmul,one_nsmul]
      abel

theorem corridor (s:Nat→State n K) (a anchor d₀ dK:Fin (K+1)) (ha:a+a=1)
    (h:∀i<K,Voltage (s i) (s (i+1)) a∧Voltage (s i) (s (i+1)) (-a)):
    ∃ d:Nat→Fin (K+1),d 0=d₀∧d K=dK∧
      ∀i<K,Compatible anchor (d i) (d (i+1)) (s i) (s (i+1)):=by
  obtain ⟨d,H0,HK,H⟩:=all_depths a d₀ dK ha
  refine ⟨d,H0,HK,?_⟩
  intro i hi
  rcases H i hi with E|E
  · rw [E]
    exact voltage_contact (h i hi).1 anchor (d i)
  · rw [E,sub_eq_add_neg]
    exact voltage_contact (h i hi).2 anchor (d i)
end GenericVoltageCorridor
#print axioms GenericVoltageCorridor.corridor
