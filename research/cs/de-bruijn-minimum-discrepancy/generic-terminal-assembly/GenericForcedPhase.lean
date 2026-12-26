import GenericFree
import Mathlib.Tactic
namespace GenericForcedPhase
open GenericFree

/-- Before cyclically cutting at r, increment the old prefix.
    Rotation itself does not affect which letters are absent. -/
def shifted {m k:Nat} (w:Word m k) (r:Nat) (i:Fin m):Fin (k+1):=
    if i.val<r then w i+1 else w i

def MissPair {m k:Nat} (w:Word m k) (r:Nat) (a:Fin (k+1)):Prop :=
    ∀ i,shifted w r i≠a ∧ shifted w r i≠a+1

theorem miss_iff {m k:Nat} (w:Word m k) (r:Nat) (a:Fin (k+1)):
    MissPair w r a ↔ Missing w a ∧
      (∀ i:Fin m,i.val<r→w i≠a-1) ∧
      (∀ i:Fin m,r ≤ i.val→w i≠a+1) := by
  constructor
  · intro H
    refine ⟨?_,?_,?_⟩
    · intro i E
      by_cases hi:i.val<r
      · exact (H i).2 (by simp [shifted,hi,E])
      · exact (H i).1 (by simp [shifted,hi,E])
    · intro i hi E
      exact (H i).1 (by simp [shifted,hi,E])
    · intro i hi E
      exact (H i).2 (by simp [shifted,show ¬i.val<r by omega,E])
  · rintro ⟨ha,hp,hs⟩ i
    by_cases hi:i.val<r
    · rw [shifted,if_pos hi]
      constructor
      · intro E
        exact hp i hi (by rw [←E];simp)
      · intro E
        exact ha i (add_right_cancel E)
    · rw [shifted,if_neg hi]
      exact ⟨ha i,hs i (by omega)⟩

theorem neighbors_ne {k:Nat} (hk:2≤k) (a:Fin (k+1)):a-1≠a+1:=by
  intro H
  have E:=congrArg (fun x:Fin (k+1)=>x-a+1) H
  rw [show a-1-a+1=0 by abel,show a+1-a+1=1+1 by abel] at E
  have h1:(1:Fin (k+1)).val=1:=by
    cases k with
    | zero=>omega
    | succ k=>exact Fin.val_one k
  have V:=congrArg (fun x:Fin (k+1)=>x.val) E
  rw [Fin.val_zero,Fin.val_add,h1,Nat.mod_eq_of_lt (show 1+1<k+1 by omega)] at V
  omega

/-- Exact forced/free characterization for any alphabet size at least
    three. No enumeration of all register phases is necessary. -/
theorem forced_iff {m k:Nat} (hk:2≤k) (w:Word m k):
    (∃ r≤m,∃ a,MissPair w r a) ↔ ¬ Free w := by
  classical
  constructor
  · rintro ⟨r,hr,a,H⟩ hf
    obtain ⟨ha,hp,hs⟩:=(miss_iff w r a).mp H
    obtain ⟨x,y,hxy,hx,hy⟩:=hf a ha
    have Hx:r≤x.val:=by by_contra! hx';exact hp x hx' hx
    exact hs y (by have :=hxy;omega) hy
  · intro H
    obtain ⟨a,ha,hn⟩:∃ a,Missing w a∧¬Witness w a:=by
      by_contra h
      apply H
      intro a ha
      by_contra hn
      exact h ⟨a,ha,hn⟩
    let A:Finset (Fin m):=Finset.univ.filter (fun i=>w i=a-1)
    by_cases E:A.Nonempty
    · let j:=A.min' E
      have hj:w j=a-1:=(Finset.mem_filter.mp (Finset.min'_mem A E)).2
      refine ⟨j.val,j.isLt.le,a,(miss_iff w j.val a).mpr ⟨ha,?_,?_⟩⟩
      · intro i hi hx
        have M:i∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
        have :=Finset.min'_le A i M
        change j ≤ i at this
        omega
      · intro i hi hy
        by_cases E':i=j
        · subst i;exact neighbors_ne hk a (hj.symm.trans hy)
        · have B:j < i:=by
            change j ≤ i at hi
            exact lt_of_le_of_ne hi (Ne.symm E')
          exact hn ⟨j,i,B,hj,hy⟩
    · refine ⟨m,le_rfl,a,(miss_iff w m a).mpr ⟨ha,?_,?_⟩⟩
      · intro i hi hx
        exact E ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
      · intro i hi;exact False.elim (by have :=i.isLt;omega)
end GenericForcedPhase
#print axioms GenericForcedPhase.forced_iff
