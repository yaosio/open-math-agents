import GenericFree
import Mathlib.Tactic
namespace FreeHeadCriterion
open GenericFree
set_option maxHeartbeats 0
variable {m K:Nat}

def Bad (u:Word m K) (a:Fin (K+1)):Prop:=Missing u a ∧ ¬Witness u a

theorem missing_cons (u:Word m K) (b a:Fin (K+1)):
    Missing (Fin.cons b u) a ↔ b≠a ∧ Missing u a:=by
  constructor
  · intro h;exact ⟨h 0,fun i=>h i.succ⟩
  · rintro ⟨hb,hu⟩ i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact hb
    · exact hu j

theorem witness_cons (u:Word m K) (b a:Fin (K+1)):
    Witness (Fin.cons b u) a ↔ Witness u a ∨ (b=a-1 ∧ ∃ j,u j=a+1):=by
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩
    revert hij hi hj
    refine Fin.cases ?_ (fun p=>?_) i
    · intro hij hi hj
      right
      refine ⟨hi,?_⟩
      revert hij hj
      refine Fin.cases ?_ (fun q=>?_) j
      · intro H;exact False.elim ((lt_irrefl _) H)
      · intro _ H;exact ⟨q,H⟩
    · intro hij hi hj
      left
      revert hij hj
      refine Fin.cases ?_ (fun q=>?_) j
      · intro H;exact False.elim (Nat.not_lt_zero _ H)
      · intro H Hj
        exact ⟨p,q,Fin.succ_lt_succ_iff.mp H,hi,Hj⟩
  · rintro (⟨i,j,H,hi,hj⟩|⟨H,j,hj⟩)
    · exact ⟨i.succ,j.succ,Fin.succ_lt_succ_iff.mpr H,hi,hj⟩
    · exact ⟨0,j.succ,by change 0<j.val+1;omega,H,hj⟩

/-- Adding one head letter repairs exactly its own missing letter
and, if the successor is available, the next missing letter. -/
theorem free_cons_iff (u:Word m K) (b:Fin (K+1)):
    Free (Fin.cons b u) ↔
      ∀ a,Bad u a→a=b ∨ (b=a-1 ∧ ∃ j,u j=a+1):=by
  constructor
  · intro h a ⟨ha,hw⟩
    by_cases E:a=b
    · exact Or.inl E
    · have W:=h a ((missing_cons u b a).2 ⟨Ne.symm E,ha⟩)
      exact Or.inr (((witness_cons u b a).1 W).resolve_left hw)
  · intro h a ha
    obtain ⟨hb,hu⟩:=(missing_cons u b a).1 ha
    by_cases W:Witness u a
    · exact (witness_cons u b a).2 (Or.inl W)
    · rcases h a ⟨hu,W⟩ with E|H
      · exact False.elim (hb E.symm)
      · exact (witness_cons u b a).2 (Or.inr H)

/-- If at most one missing symbol lacks a tail witness, a head can
always be chosen. -/
theorem one_bad (u:Word m K) (a:Fin (K+1))
    (h:∀ b,Bad u b→b=a):Free (Fin.cons a u):=
  (free_cons_iff u a).2 (fun b hb=>Or.inl (h b hb))

/-- Two consecutive bad symbols are repaired by one head when the
following symbol is present. -/
theorem adjacent_bad (u:Word m K) (a:Fin (K+1))
    (h:∀ b,Bad u b→b=a∨b=a+1)
    (hs:∃ j,u j=a+2):Free (Fin.cons a u):=by
  apply (free_cons_iff u a).2
  intro b hb
  rcases h b hb with rfl|rfl
  · exact Or.inl rfl
  · right
    refine ⟨by abel,?_⟩
    obtain ⟨j,hj⟩:=hs
    exact ⟨j,by rw [hj,add_assoc];congr 1;apply Fin.ext;change 2%(K+1)=(1%(K+1)+1%(K+1))%(K+1);rw [Nat.mod_add_mod,Nat.add_mod_mod]⟩

end FreeHeadCriterion
#print axioms FreeHeadCriterion.free_cons_iff
