import GenericCorridorPattern
import GenericVoltageCorridor
import GenericDelta
import Mathlib.Tactic
namespace GenericCorridorBridge
open GenericCorridorPattern GenericRegister GenericDelta Equiv Equiv.Perm
set_option maxHeartbeats 0
variable {K:Nat}

def fromList {n:Nat} (d:L K):State n K:=fun i=>-(d.take (i.val+1)).sum

theorem delta_from {n:Nat} {d:L K} (hl:d.length=n+1) (hs:d.sum=(-1:Fin (K+1))):
    List.ofFn (delta (fromList (n:=n) d))=d:=by
  apply List.ext_getElem
  · simpa using hl.symm
  · intro i h1 h2
    simp only [List.getElem_ofFn,delta]
    by_cases H:i=0
    · subst i
      rw [dif_pos rfl]
      simp only [fromList,Fin.val_last,Fin.val_mk,Nat.zero_add]
      have H1:(d.take 1).sum=d[0]:=by
        simpa using List.sum_take_succ d 0 h2
      have Ht:(d.take (n+1)).sum=d.sum:=by rw [←hl,List.take_length]
      rw [Ht,hs,show (0:Fin (n+1)).val=0 by rfl,H1];abel
    · rw [dif_neg H]
      simp only [fromList,Fin.val_last,Fin.val_mk]
      rw [show i-1+1=i by omega,List.sum_take_succ d i h2]
      abel

theorem rotated_list {n:Nat} (d:State n K):
    List.ofFn (R n K d)= (List.ofFn d).drop 1++(List.ofFn d).take 1:=by
  rw [List.ofFn_succ']
  have E:(fun i:Fin n=>R n K d i.castSucc)=(fun i:Fin n=>d i.succ):=by
    funext i;simp [R_apply,append]
  rw [E]
  have H:List.ofFn d=d 0::List.ofFn (fun i:Fin n=>d i.succ):=List.ofFn_succ
  rw [H]
  simp [R_apply,append,head,List.concat_eq_append]

theorem rotated_pow {n:Nat} (d:State n K) (i:Nat):
    List.ofFn ((R n K^i) d)=(List.ofFn d).rotate i:=by
  induction i with
  | zero=>simp
  | succ i ih=>
    rw [pow_succ',mul_apply,rotated_list,ih]
    have H:1≤((List.ofFn d).rotate i).length:=by simp
    rw [←List.rotate_eq_drop_append_take H,List.rotate_rotate]

theorem cyclic_R {n:Nat} {s t:State n K} (h:Cyclic (List.ofFn s) (List.ofFn t)):
    ∃ j:Nat,(R n K^j) s=t:=by
  obtain ⟨a,b,ha,hb⟩:=h
  refine ⟨a.length,?_⟩
  have H:List.ofFn ((R n K^a.length) s)=List.ofFn t:=by
    rw [rotated_pow,ha,hb,List.rotate_eq_drop_append_take (by simp)]
    simp
  exact List.ofFn_inj.mp H

theorem cyclic_symm {x y:L K} (h:Cyclic x y):Cyclic y x:=by
  obtain ⟨a,b,ha,hb⟩:=h
  exact ⟨b,a,hb,ha⟩

theorem same_cycle_lists {n:Nat} (hn:0<n) {s t:State n K}
    (h:Cyclic (List.ofFn (delta s)) (List.ofFn (delta t))):
    (F n K).SameCycle s t:=by
  obtain ⟨j,H⟩:=cyclic_R h
  exact same_of_delta hn H.symm


theorem edit_zero_list {n:Nat} (hn:0<n) (s:State n K) (v:Fin (K+1)) (tail:L K)
    (h:List.ofFn (delta s)=[0,0]++tail):
    List.ofFn (delta (changeHead s v))=[-v,v]++tail:=by
  rw [delta_change hn]
  have hlen:n+1=2+tail.length:=by
    have H:=congrArg List.length h
    simp at H
    omega
  have at0:delta s 0=0:=by
    have H:=congrArg (fun l:L K=>l[0]?) h
    simpa using H
  have at1:delta s 1=0:=by
    have H:=congrArg (fun l:L K=>l[1]?) h
    have E:(1:Fin (n+1)).val=1:=by change 1%(n+1)=1;exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨hh,Hh⟩ : ∃ hh:1<n+1,delta s ⟨1,hh⟩=0 := by simpa using H
    have Hf:(⟨1,hh⟩:Fin (n+1))=1:=Fin.ext E.symm
    rwa [Hf] at Hh
  apply List.ext_getElem
  · simp [hlen];omega
  · intro i h1 h2
    simp only [List.getElem_ofFn,editAt]
    by_cases H:i=0
    · subst i
      simp [at0]
    · by_cases H1:i=1
      · subst i
        have E:(⟨1,by omega⟩:Fin (n+1))=1:=Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
        rw [E,if_neg (by
          intro E;have V:=congrArg Fin.val E
          simp [Fin.val_one,Nat.mod_eq_of_lt (by omega:1<n+1)] at V)]
        simp [at1]
      · have E0:(⟨i,by simpa using h1⟩:Fin (n+1))≠0:=fun e=>H (congrArg Fin.val e)
        have E1:(⟨i,by simpa using h1⟩:Fin (n+1))≠(0:Fin (n+1))+1:=by
          intro e;apply H1
          have V:=congrArg Fin.val e
          simpa [Fin.val_one,Nat.mod_eq_of_lt (by omega:1<n+1)] using V
        rw [if_neg E0,if_neg E1]
        have HH:=congrArg (fun l:L K=>l[i]?) h
        have HH':([0,0]++tail)[i]?=([-v,v]++tail)[i]?:=by
          have Hi:2 ≤ i :=by omega
          obtain ⟨j,rfl⟩ : ∃ j:Nat,i=j+2:=⟨i-2,by omega⟩
          rfl
        rw [HH'] at HH
        have hi:i<n+1:=by simpa using h1
        rw [List.getElem?_eq_getElem (by simpa using hi),List.getElem_ofFn,List.getElem?_eq_getElem h2] at HH
        exact Option.some.inj HH

theorem voltage_of_lists {n:Nat} (hn:0<n) {s t:State n K} {v:Fin (K+1)}
    (hs:(List.ofFn (delta s)).sum=(-1:Fin (K+1)))
    (h:DeltaVoltage (List.ofFn (delta s)) (List.ofFn (delta t)) v):
    GenericVoltageCorridor.Voltage s t v:=by
  obtain ⟨pre,suf,H,HR⟩:=h
  let x:State n K:=(F n K^pre.length) s
  have hx:(F n K).SameCycle s x:=SameCycle.rfl.pow_right
  have dx:List.ofFn (delta x)=[0,0]++suf++pre:=by
    dsimp only [x]
    rw [delta_rotate hn,rotated_pow,H,List.rotate_eq_drop_append_take (by simp)]
    simp [List.append_assoc]
  let y:=changeHead x v
  have dy:List.ofFn (delta y)=[-v,v]++suf++pre:=by
    exact edit_zero_list hn x v (suf++pre) (by simpa [List.append_assoc] using dx)
  let d:=pre++[-v,v]++suf
  have dl:d.length=n+1:=by
    have E:=congrArg List.length H;simp at E
    simpa [d] using E.symm
  have ds:d.sum=(-1:Fin (K+1)):=by
    rw [H] at hs
    simpa [d,List.sum_append] using hs
  let w:=fromList (n:=n) d
  have dw:List.ofFn (delta w)=d:=delta_from dl ds
  have hwy:(F n K).SameCycle w y:=by
    apply same_cycle_lists hn
    rw [dw,dy]
    exact ⟨pre,[-v,v]++suf,by simp [d,List.append_assoc],by simp [List.append_assoc]⟩
  have hwt:(F n K).SameCycle w t:=by apply same_cycle_lists hn;rw [dw];exact HR
  refine ⟨x,y,hx,hwt.symm.trans hwy,?_,?_⟩
  · intro j hj
    have H:j.val≠0:=fun e=>hj (Fin.ext e)
    simp [y,change_index,H]
  · have E:head (changeHead x v)=head x+v:=head_change x v
    change head (changeHead x v)-head x=v
    rw [E];abel

end GenericCorridorBridge
#print axioms GenericCorridorBridge.delta_from
#print axioms GenericCorridorBridge.same_cycle_lists
