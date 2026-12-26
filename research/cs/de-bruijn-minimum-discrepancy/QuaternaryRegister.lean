import BinaryJoin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

namespace QuaternaryRegister
open Equiv Equiv.Perm BinaryJoin
abbrev State (n:Nat) := Fin (n+1)→Fin 4

def head {n:Nat} (s:State n) := s 0

def append {n:Nat} (s:State n) (b:Fin 4) : State n :=
  Fin.snoc (fun i:Fin n=>s i.succ) b

def F (n:Nat) : Perm (State n) where
  toFun s:=append s (head s+1)
  invFun s:=Fin.cons (s (Fin.last n)-1) (fun i:Fin n=>s i.castSucc)
  left_inv s:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> simp [append,head]
  right_inv s:=by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,head]

def changeHead {n:Nat} (s:State n) (d:Fin 4) : State n :=
  Fin.cons (s 0+d) (fun i:Fin n=>s i.succ)

def translateQ {n:Nat} (s:State n) (d:Fin 4) : State n := fun i=>s i+d

@[simp] theorem F_apply {n:Nat} (s:State n) : F n s=append s (head s+1) := rfl

theorem append_index {n:Nat} (s:State n) (b:Fin 4) (i:Fin (n+1)) :
    append s b i=if h:i.val<n then s ⟨i.val+1,by omega⟩ else b := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [append]
  · simp [append,j.isLt]
    rfl

theorem pow_index {n:Nat} (s:State n) (t:Nat) (ht:t≤n+1) (i:Fin (n+1)) :
    (F n ^ t) s i =
      if h:i.val+t<n+1 then s ⟨i.val+t,h⟩ else s ⟨i.val+t-(n+1),by have hi:=i.isLt;omega⟩+1 := by
  induction t generalizing i with
  | zero => simp [i.isLt]
  | succ t ih =>
    rw [pow_succ',mul_apply,F_apply,append_index]
    split
    · rename_i h
      rw [ih (by omega)]
      simp only [Fin.val_mk]
      by_cases H:i.val+(t+1)<n+1
      · rw [dif_pos (by omega : i.val+1+t<n+1),dif_pos H]
        congr 1; apply Fin.ext; simp; omega
      · rw [dif_neg (by omega : ¬i.val+1+t<n+1),dif_neg H]
        congr 2; apply Fin.ext; simp; omega
    · rename_i h
      have hi:i.val=n:=by have H:=i.isLt; omega
      simp only [head]
      rw [ih (by omega)]
      simp [show t<n+1 by omega,show ¬i.val+(t+1)<n+1 by omega]
      congr 2; omega

theorem pow_translate {n:Nat} (s:State n) : (F n^(n+1)) s=translateQ s 1 := by
  funext i
  rw [pow_index s (n+1) (by omega)]
  simp [translateQ,show ¬i.val+(n+1)<n+1 by omega]

theorem translate_cycle {n:Nat} (s:State n) (d:Fin 4) : (F n).SameCycle s (translateQ s d) := by
  fin_cases d
  · change (F n).SameCycle s (translateQ s 0)
    have H:translateQ s 0=s:=by funext i; simp [translateQ]
    rw [H]
  · change (F n).SameCycle s (translateQ s 1)
    rw [←pow_translate]; exact SameCycle.rfl.pow_right
  · change (F n).SameCycle s (translateQ s 2)
    have H : translateQ s 2=translateQ (translateQ s 1) 1 := by
      funext i; simp [translateQ,add_assoc]
    rw [H,←pow_translate,←pow_translate]
    exact SameCycle.rfl.pow_right.pow_right
  · change (F n).SameCycle s (translateQ s 3)
    have H:translateQ s 3=translateQ (translateQ (translateQ s 1) 1) 1:=by
      funext i; simp [translateQ,add_assoc]
    rw [H,←pow_translate,←pow_translate,←pow_translate]
    exact SameCycle.rfl.pow_right.pow_right.pow_right

theorem translate_comm {n:Nat} (s:State n) (a b:Fin 4) :
    changeHead (translateQ s a) b=translateQ (changeHead s b) a := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [changeHead,translateQ,add_assoc,add_comm,add_left_comm]
  · simp [changeHead,translateQ]

theorem head_change {n:Nat} (s:State n) (d:Fin 4) :
    head (changeHead s d)=head s+d := by simp [head,changeHead]

theorem change_twice {n:Nat} (s:State n) (d e:Fin 4) :
    changeHead (changeHead s d) e=changeHead s (d+e) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [changeHead,add_assoc]

theorem change_zero {n:Nat} (s:State n) : changeHead s 0=s := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [changeHead]

theorem append_choice {n:Nat} (s:State n) (b:Fin 4) :
    append s b=F n (changeHead s (b-(head s+1))) := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [append,head,changeHead]; abel
  · simp [append,head,changeHead]

def root (n:Nat) : State n:=fun _=>0

def window {n:Nat} (s:State n) (t:Nat) (ht:t≤n+1) : State n :=
  fun i=>if h:i.val+t<n+1 then 0 else s ⟨i.val+t-(n+1),by have hi:=i.isLt;omega⟩

theorem window_zero {n:Nat} (s:State n) : window s 0 (by omega)=root n := by
  funext i; simp [window,root,i.isLt]

theorem window_full {n:Nat} (s:State n) : window s (n+1) (by omega)=s := by
  funext i
  unfold window
  rw [dif_neg (by omega)]
  congr 1; apply Fin.ext; simp

theorem window_step {n:Nat} (s:State n) (t:Nat) (ht:t<n+1) :
    append (window s t (by omega)) (s ⟨t,ht⟩) = window s (t+1) (by omega) := by
  funext i
  rw [append_index]
  split
  · rename_i h
    unfold window
    by_cases H:i.val+(t+1)<n+1
    · rw [dif_pos (by change i.val+1+t<n+1;omega),dif_pos H]
    · rw [dif_neg (by change ¬i.val+1+t<n+1;omega),dif_neg H]
      congr 1; apply Fin.ext; simp; omega
  · rename_i h
    have hi:i.val=n:=by have H:=i.isLt;omega
    simp only [window]
    rw [dif_neg (by omega)]
    congr 1; apply Fin.ext; simp; omega

theorem connected (n:Nat) (S:Finset (State n)) (hr:root n∈S)
    (hF:∀ a,F n a∈S ↔ a∈S) (hT:∀ a∈S,∀ d,changeHead a d∈S) : S=Finset.univ := by
  classical
  ext s
  simp only [Finset.mem_univ,iff_true]
  have H : ∀ t:Nat,∀ ht:t≤n+1,window s t ht∈S := by
    intro t
    induction t with
    | zero => intro ht; rw [window_zero]; exact hr
    | succ t ih =>
      intro ht
      rw [←window_step s t (by omega),append_choice]
      exact (hF _).2 (hT _ (ih (by omega)) _)
  have H':=H (n+1) (by omega)
  rwa [window_full] at H'

end QuaternaryRegister
#print axioms QuaternaryRegister.connected
#print axioms QuaternaryRegister.translate_cycle
