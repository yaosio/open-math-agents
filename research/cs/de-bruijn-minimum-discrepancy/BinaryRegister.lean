import BinaryGreedy
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace BinaryRegister
open Equiv Equiv.Perm BinaryGreedy
abbrev State (n:Nat) := Fin (n+1) → Bool

def head {n:Nat} (s:State n) : Bool := s 0
def append {n:Nat} (s:State n) (b:Bool) : State n :=
  Fin.snoc (fun i:Fin n=>s i.succ) b

def F (n:Nat) : Perm (State n) where
  toFun s:=append s (!(head s))
  invFun s:=Fin.cons (!(s (Fin.last n))) (fun i:Fin n=>s i.castSucc)
  left_inv s:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [append,head]
    · simp [append]
  right_inv s:=by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp [append,head]
    · simp [append]

def T (n:Nat) : Perm (State n) where
  toFun s:=Fin.cons (!(head s)) (fun i:Fin n=>s i.succ)
  invFun s:=Fin.cons (!(head s)) (fun i:Fin n=>s i.succ)
  left_inv s:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> simp [head]
  right_inv s:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> simp [head]

def C {n:Nat} (s:State n) : State n := fun i=>!(s i)
def wt {n:Nat} (s:State n) : Int := ∑ i, if s i then (1:Int) else 0

@[simp] theorem F_apply {n:Nat} (s:State n) : F n s=append s (!(head s)) := rfl
@[simp] theorem T_zero {n:Nat} (s:State n) : T n s 0=!(s 0) := by simp [T,head]
theorem T_twice {n:Nat} (s:State n) : T n (T n s)=s := (T n).left_inv _
theorem T_ne {n:Nat} (s:State n) : T n s≠s := by
  intro H
  have h := congrFun H 0
  rw [T_zero] at h
  cases h' : s 0 <;> simp_all

theorem C_comm {n:Nat} (s:State n) : T n (C s)=C (T n s) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [T,C,head]

theorem wt_append {n:Nat} (s:State n) (b:Bool) :
    wt (append s b)=wt s-(if head s then 1 else 0)+(if b then 1 else 0) := by
  unfold head wt
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  simp only [append,Fin.snoc_castSucc,Fin.snoc_last]
  rw [add_comm (if s 0=true then (1:Int) else 0) _,add_sub_cancel_right]

theorem wt_T {n:Nat} (s:State n) :
    wt (T n s)=wt s+(if head s then -1 else 1) := by
  unfold wt
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [T,head]
  by_cases h:s 0=true
  · simp [h]
  · have hf:s 0=false:=Bool.eq_false_iff.mpr h
    simp [hf,add_comm]

theorem inc {n:Nat} (s:State n) :
    wt (F n s)=wt s+(if head s then -1 else 1) := by
  rw [F_apply,wt_append]
  cases h:head s <;> simp [h] <;> omega

theorem flat {n:Nat} (s:State n) : wt (F n (T n s))=wt s := by
  rw [inc,wt_T]
  change wt s+(if head s then -1 else 1)+(if T n s 0 then -1 else 1)=wt s
  rw [T_zero]
  cases h:s 0 <;> simp [h,head] <;> omega

theorem weight_bound {n:Nat} (s:State n) : 0≤wt s ∧ wt s≤n+1 := by
  unfold wt
  refine ⟨Finset.sum_nonneg (fun i _=>by split <;> omega),?_⟩
  calc
    _ ≤ ∑ _i:Fin (n+1), (1:Int) := Finset.sum_le_sum (fun i _=>by split <;> omega)
    _ = _ := by simp

theorem top_ones {n:Nat} (s:State n) (h:wt s=n+1) : ∀ i,s i=true := by
  intro i
  by_contra! hno
  have hfalse:s i=false:=Bool.eq_false_iff.mpr hno
  have Hcard : ((Finset.univ.filter (fun j:Fin (n+1)=>s j=true)).card:Int)=n+1 := by simpa [wt] using h
  have Hsub : (Finset.univ.filter (fun j:Fin (n+1)=>s j=true))⊆Finset.univ.erase i := by
    intro j hj
    simp at hj
    exact Finset.mem_erase.mpr ⟨fun he=>by subst j; simp [hfalse] at hj,Finset.mem_univ _⟩
  have Hle:=Finset.card_le_card Hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)] at Hle
  simp at Hle
  omega

theorem append_index {n:Nat} (s:State n) (b:Bool) (i:Fin (n+1)) :
    append s b i=if h:i.val<n then s ⟨i.val+1,by omega⟩ else b := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [append]
  · simp [append,j.isLt]
    rfl

theorem pow_index {n:Nat} (s:State n) (t:Nat) (ht:t≤n+1) (i:Fin (n+1)) :
    (F n ^ t) s i =
      if h:i.val+t<n+1 then s ⟨i.val+t,h⟩ else !(s ⟨i.val+t-(n+1),by have hi:=i.isLt;omega⟩) := by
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
        congr 1
        apply Fin.ext
        simp
        omega
      · rw [dif_neg (by omega : ¬i.val+1+t<n+1),dif_neg H]
        congr 2
        apply Fin.ext
        simp
        omega
    · rename_i h
      have hi:i.val=n:=by have H:=i.isLt; omega
      simp only [head]
      rw [ih (by omega)]
      simp [show t<n+1 by omega,show ¬i.val+(t+1)<n+1 by omega]
      congr 2
      omega

theorem pow_complement {n:Nat} (s:State n) : (F n^(n+1)) s=C s := by
  funext i
  rw [pow_index s (n+1) (by omega)]
  simp [C,show ¬i.val+(n+1)<n+1 by omega]

def root (n:Nat) : State n := fun _=>false

def window {n:Nat} (s:State n) (t:Nat) (ht:t≤n+1) : State n :=
  fun i=>if h:i.val+t<n+1 then false else s ⟨i.val+t-(n+1),by have hi:=i.isLt; omega⟩

theorem window_zero {n:Nat} (s:State n) : window s 0 (by omega)=root n := by
  funext i
  simp [window,root,i.isLt]

theorem window_full {n:Nat} (s:State n) : window s (n+1) (by omega)=s := by
  funext i
  unfold window
  rw [dif_neg (by omega)]
  congr 1
  apply Fin.ext
  simp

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
      congr 1
      apply Fin.ext
      simp
      omega
  · rename_i h
    have hi:i.val=n:=by have H:=i.isLt;omega
    simp only [window]
    rw [dif_neg (by omega)]
    congr 1
    apply Fin.ext
    simp
    omega

theorem append_choice {n:Nat} (s:State n) (b:Bool) :
    append s b=F n s ∨ append s b=F n (T n s) := by
  cases h:head s <;> cases b <;> change s 0=_ at h
  · right
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,head,T,h]
  · left; simp [head,h]
  · left; simp [head,h]
  · right
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,head,T,h]

theorem connected (n:Nat) (S:Finset (State n)) (hr:root n∈S)
    (hF:∀ a,F n a∈S ↔ a∈S) (hT:∀ a∈S,T n a∈S) : S=Finset.univ := by
  classical
  ext s
  simp only [Finset.mem_univ,iff_true]
  have H : ∀ t:Nat, ∀ ht:t≤n+1,window s t ht∈S := by
    intro t
    induction t with
    | zero => intro ht; rw [window_zero]; exact hr
    | succ t ih =>
      intro ht
      rw [←window_step s t (by omega)]
      rcases append_choice (window s t (by omega)) (s ⟨t,by omega⟩) with H|H
      · rw [H]; exact (hF _).2 (ih (by omega))
      · rw [H]; exact (hF _).2 (hT _ (ih (by omega)))
  have H' := H (n+1) (by omega)
  rwa [window_full] at H'

noncomputable def data (n:Nat) : Data (State n) where
  F:=F n
  T:=T n
  C:=C
  root:=root n
  h:=head
  w:=wt
  n:=n+1
  Tinvolution:=T_twice
  Tne:=T_ne
  Ccycle:=fun s=>by rw [←pow_complement]; exact SameCycle.rfl.pow_right
  Ccomm:=C_comm
  Cbit:=fun _=>rfl
  Tbit:=fun s=>T_zero s
  inc:=inc
  flat:=flat
  weight_bound:=weight_bound
  top_root:=by
    intro s hs
    have H:s=C (root n):=by funext i; exact top_ones s hs i
    rw [H,←pow_complement]; exact SameCycle.rfl.pow_right
  connected:=connected n

end BinaryRegister
#print axioms BinaryRegister.data
