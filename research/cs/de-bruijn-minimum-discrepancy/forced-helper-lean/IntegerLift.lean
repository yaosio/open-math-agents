import IntegerDelta
import GenericCorridorBridge
import BalancedChecksum
import Mathlib.Tactic
namespace IntegerLift
open IntegerRegister IntegerDelta BalancedTailSparse
  BalancedTailTwisted BalancedChecksum CenteredChecksum Equiv Equiv.Perm
set_option maxHeartbeats 0

theorem res_add (x y:Int):res (x+y)=res x+res y:=by
  apply Fin.ext
  rw [Fin.val_add]
  have X:=res_int x
  have Y:=res_int y
  have Z:=res_int (x+y)
  omega
theorem res_one:res 1=1:=by decide
theorem res_cast (a:Fin 5):res a.val=a:=by
  apply Fin.ext
  have H:=res_int (a.val:Int)
  have h:a.val<5:=a.isLt
  omega

def reduce {n:Nat} (w:State n):GenericRegister.State n 4:=fun i=>res (w i)

theorem reduce_phase {n:Nat} (s:State n) (r:Nat):
    reduce ((F n^r) s)=(GenericRegister.F n 4^r) (reduce s):=by
  induction r with
  | zero=>simp
  | succ r ih=>
    rw [pow_succ',pow_succ',mul_apply,mul_apply,←ih]
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp [F_apply,GenericRegister.F_apply,append,GenericRegister.append,head,GenericRegister.head,reduce,res_add,res_one]
    · simp [F_apply,GenericRegister.F_apply,append,GenericRegister.append,reduce]

theorem from_fin (s:GenericRegister.State n 4):
    reduce (fun i=>(s i).val)=s:=by
  funext i
  exact res_cast (s i)

theorem R_list {n:Nat} (d:State n):
    List.ofFn (R n d)= (List.ofFn d).drop 1++(List.ofFn d).take 1:=by
  rw [List.ofFn_succ']
  have E:(fun i:Fin n=>R n d i.castSucc)=(fun i:Fin n=>d i.succ):=by
    funext i;simp [R_apply,append]
  rw [E]
  have H:List.ofFn d=d 0::List.ofFn (fun i:Fin n=>d i.succ):=List.ofFn_succ
  rw [H]
  simp [R_apply,append,head,List.concat_eq_append]

theorem R_pow_list {n:Nat} (d:State n) (i:Nat):
    List.ofFn ((R n^i) d)=(List.ofFn d).rotate i:=by
  induction i with
  | zero=>simp
  | succ i ih=>
    rw [pow_succ',mul_apply,R_list,ih]
    have H:1≤((List.ofFn d).rotate i).length:=by simp
    rw [←List.rotate_eq_drop_append_take H,List.rotate_rotate]

theorem delta_list {n:Nat} (s:State n):
    List.ofFn (delta s)=twisted (s 0) (List.ofFn (fun i:Fin n=>s i.succ)):=by
  let xs:=List.ofFn (fun i:Fin n=>s i.succ)
  have HL:xs.length=n:=List.length_ofFn
  have EW:s 0::xs=List.ofFn s:=List.ofFn_succ.symm
  have Hlast:(s 0::xs).getLastD 0=s (Fin.last n):=by
    rw [EW,List.ofFn_succ']
    simp [List.concat_eq_append]
  unfold twisted
  rw [Hlast,EW]
  apply List.ext_getElem
  · simp [differ,HL]
  · intro i hi hj
    by_cases H:i=0
    · subst i;simp [delta]
    · obtain ⟨j,rfl⟩ : ∃ j:Nat,i=j+1:=⟨i-1,by omega⟩
      simp only [List.getElem_ofFn,delta,dif_neg H,List.getElem_cons_succ,Nat.add_sub_cancel]
      unfold differ
      rw [List.getElem_zipWith,List.getElem_ofFn,List.getElem_tail,List.getElem_ofFn]

end IntegerLift
#print axioms IntegerLift.delta_list
#print axioms IntegerLift.reduce_phase
