import IntegerRegister
import Mathlib.Tactic

namespace IntegerDelta
open Equiv Equiv.Perm IntegerRegister


def changeHead {n:Nat} (s:State n) (d:Int):State n :=
  Fin.cons (s 0+d) (fun i:Fin n=>s i.succ)

theorem head_change {n:Nat} (s:State n) (d:Int):head (changeHead s d)=head s+d:=by simp [head,changeHead]


def delta {n:Nat} (s:State n) : State n :=
  fun i=>if h:i.val=0 then s (Fin.last n)-s 0-1 else
    s ⟨i.val-1,by have hi:=i.isLt;omega⟩-s i

def R (n:Nat) : Perm (State n) where
  toFun s:=append s (head s)
  invFun s:=Fin.cons (s (Fin.last n)) (fun i:Fin n=>s i.castSucc)
  left_inv s:=by
    funext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [append,head]
  right_inv s:=by
    funext i; refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,head]

@[simp] theorem R_apply {n:Nat} (s:State n) : R n s=append s (head s):=rfl

theorem delta_F {n:Nat} (hn:0<n) (s:State n) :
    delta (F n s)=R n (delta s) := by
  funext i
  rw [F_apply,R_apply]
  change (if h:i.val=0 then (append s (head s+1)) (Fin.last n)-(append s (head s+1)) 0-1
    else (append s (head s+1)) ⟨i.val-1,by have hi:=i.isLt;omega⟩-(append s (head s+1)) i) =
      append (delta s) (head (delta s)) i
  rw [append_index (delta s)]
  by_cases h0:i.val=0
  · have E:i=0:=Fin.ext h0
    subst i
    rw [dif_pos (show (0:Fin (n+1)).val=0 from rfl),dif_pos (show (0:Fin (n+1)).val<n from hn),append_index s _ (Fin.last n),dif_neg (by simp),
      append_index s _ 0,dif_pos (show (0:Fin (n+1)).val<n from hn)]
    change s 0+1-s ⟨0+1,by omega⟩-1 = delta s ⟨0+1,by omega⟩
    unfold delta
    rw [dif_neg (by change (0+1:Nat)≠0; omega)]
    simp
    abel
  · rw [dif_neg h0]
    by_cases hN:i.val<n
    · rw [dif_pos hN,append_index s,append_index s]
      have Hi:i.val-1<n:=by omega
      change (if h:i.val-1<n then s ⟨i.val-1+1,by omega⟩ else head s+1) -
        (if h:i.val<n then s ⟨i.val+1,by omega⟩ else head s+1)=delta s ⟨i.val+1,by omega⟩
      rw [dif_pos Hi,dif_pos hN]
      unfold delta
      rw [dif_neg (by change i.val+1≠0;omega)]
      have E:(⟨i.val-1+1,by have hi:=i.isLt;omega⟩:Fin (n+1))=i:=Fin.ext (by simp;omega)
      have E':(⟨i.val+1-1,by have hi:=i.isLt;omega⟩:Fin (n+1))=i:=Fin.ext (by simp)
      rw [E,E']
    · rw [dif_neg hN,append_index s,append_index s]
      have E:i.val=n:=by have hi:=i.isLt;omega
      have H:i.val-1<n:=by omega
      change (if h:i.val-1<n then s ⟨i.val-1+1,by omega⟩ else head s+1) -
        (if h:i.val<n then s ⟨i.val+1,by omega⟩ else head s+1)=delta s 0
      rw [dif_pos H,dif_neg hN]
      have hI: (⟨i.val-1+1,by have hi:=i.isLt;omega⟩:Fin (n+1))=Fin.last n := by
        apply Fin.ext; simp; omega
      rw [hI]
      simp [delta,head]
      abel

theorem delta_rotate {n:Nat} (hn:0<n) (s:State n) (t:Nat) :
    delta ((F n^t) s)=(R n^t) (delta s) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ',pow_succ',mul_apply,mul_apply,delta_F hn,ih]


end IntegerDelta
#print axioms IntegerDelta.delta_rotate
