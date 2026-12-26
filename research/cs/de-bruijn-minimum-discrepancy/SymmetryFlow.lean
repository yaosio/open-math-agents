import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic
namespace SymmetryFlow
open Equiv

variable {E V A : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq A]

def countAt (S:Finset E) (f:E→V) (v:V):Nat :=
  (S.filter fun e=>f e=v).card

theorem count_invariant (S:Finset E) (p:Perm E) (q:Perm V)
    (f:E→V) (hst:∀ e,p e∈S↔e∈S)
    (hf:∀ e,f (p e)=q (f e)) (v:V) :
    countAt S f (q v)=countAt S f v := by
  unfold countAt
  apply Finset.card_bij (fun e _ => p.symm e)
  · intro e he
    have H:=Finset.mem_filter.mp he
    have J:(p.symm e)∈S:=(hst (p.symm e)).1 (by simpa using H.1)
    have K:=hf (p.symm e)
    rw [p.apply_symm_apply,H.2] at K
    exact Finset.mem_filter.mpr ⟨J,q.injective K.symm⟩
  · intro a ha b hb H
    exact p.symm.injective H
  · intro b hb
    have H:=Finset.mem_filter.mp hb
    refine ⟨p b,Finset.mem_filter.mpr ⟨(hst b).2 H.1,?_⟩,by simp⟩
    rw [hf,H.2]

theorem count_pow (S:Finset E) (p:Perm E) (q:Perm V)
    (f:E→V) (hst:∀ e,p e∈S↔e∈S)
    (hf:∀ e,f (p e)=q (f e)) (v:V) (m:Nat):
    countAt S f ((q^m) v)=countAt S f v := by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [pow_succ',Equiv.Perm.mul_apply,count_invariant S p q f hst hf,ih]

theorem quotient_balance (S:Finset E) (p:Perm E) (q:Perm V)
    (src dst:E→V) (hst:∀ e,p e∈S↔e∈S)
    (hs:∀ e,src (p e)=q (src e))
    (hd:∀ e,dst (p e)=q (dst e))
    (reps:Finset V) (cover:∀ v,∃ r∈reps,∃ m:Nat,(q^m) r=v)
    (balance:∀ v∈reps,countAt S src v=countAt S dst v):
    ∀ v,countAt S src v=countAt S dst v := by
  intro v
  obtain ⟨r,hr,m,hm⟩:=cover v
  rw [←hm,count_pow S p q src hst hs,count_pow S p q dst hst hd]
  exact balance r hr

theorem quotient_labels (S:Finset E) (p:Perm E) (q:Perm A)
    (label:E→A) (hst:∀ e,p e∈S↔e∈S)
    (hlabel:∀ e,label (p e)=q (label e))
    (reps:Finset A) (cover:∀ v,∃ r∈reps,∃ m:Nat,(q^m) r=v)
    (unique:∀ v∈reps,countAt S label v=1):
    ∀ v,countAt S label v=1 := by
  intro v
  obtain ⟨r,hr,m,hm⟩:=cover v
  rw [←hm,count_pow S p q label hst hlabel]
  exact unique r hr

end SymmetryFlow
#print axioms SymmetryFlow.quotient_balance
#print axioms SymmetryFlow.quotient_labels
