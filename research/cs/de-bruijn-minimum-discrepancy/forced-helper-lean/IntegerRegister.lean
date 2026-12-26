import Mathlib.Tactic

namespace IntegerRegister
open Equiv Equiv.Perm

abbrev State (n:Nat):=Fin (n+1)→Int
def head {n:Nat} (s:State n):=s 0
def append {n:Nat} (s:State n) (b:Int):State n :=
  Fin.snoc (fun i:Fin n=>s i.succ) b

def F (n:Nat):Perm (State n) where
  toFun s:=append s (head s+1)
  invFun s:=Fin.cons (s (Fin.last n)-1) (fun i:Fin n=>s i.castSucc)
  left_inv s:=by
    funext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp [append,head]
  right_inv s:=by
    funext i;refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,head]

def translate {n:Nat} (s:State n) (d:Int):State n:=fun i=>s i+d
@[simp] theorem F_apply {n:Nat} (s:State n):F n s=append s (head s+1):=rfl

theorem append_index {n:Nat} (s:State n) (b:Int) (i:Fin (n+1)):
    append s b i=if h:i.val<n then s ⟨i.val+1,by omega⟩ else b:=by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [append]
  · simp [append,j.isLt];rfl

theorem pow_index {n:Nat} (s:State n) (t:Nat) (ht:t≤n+1) (i:Fin (n+1)):
    (F n^t) s i =
      if h:i.val+t<n+1 then s ⟨i.val+t,h⟩ else s ⟨i.val+t-(n+1),by have hi:=i.isLt;omega⟩+1 := by
  induction t generalizing i with
  | zero=>simp [i.isLt]
  | succ t ih=>
    rw [pow_succ',mul_apply,F_apply,append_index]
    split
    · rename_i h
      rw [ih (by omega)]
      simp only [Fin.val_mk]
      by_cases H:i.val+(t+1)<n+1
      · rw [dif_pos (by omega : i.val+1+t<n+1),dif_pos H]
        congr 1;apply Fin.ext;simp;omega
      · rw [dif_neg (by omega : ¬i.val+1+t<n+1),dif_neg H]
        congr 2;apply Fin.ext;simp;omega
    · rename_i h
      have hi:i.val=n:=by have H:=i.isLt;omega
      simp only [head]
      rw [ih (by omega)]
      simp [show t<n+1 by omega,show ¬i.val+(t+1)<n+1 by omega]
      congr 2;omega


end IntegerRegister
#print axioms IntegerRegister.pow_index
