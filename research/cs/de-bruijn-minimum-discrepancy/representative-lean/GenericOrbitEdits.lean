import GenericAssembly
import Mathlib.Tactic
namespace GenericOrbitEdits
open Equiv Equiv.Perm GenericRegister GenericAssembly

/-- A one-coordinate edit after an increment-register step is the
increment-register step of another one-coordinate edit. -/
theorem edit_step {n k:Nat} (s:State n k) (i:Fin (n+1)) (a:Fin (k+1)):
    ∃ j b,Function.update (F n k s) i a=F n k (Function.update s j b) := by
  classical
  refine Fin.lastCases ?_ (fun i=>?_) i
  · refine ⟨0,a-1,?_⟩
    funext j
    refine Fin.lastCases ?_ (fun j=>?_) j
    · simp [F_apply,append,head]
    · simp [F_apply,append,head,Fin.castSucc_ne_last,Fin.succ_ne_zero]
  · refine ⟨i.succ,a,?_⟩
    funext j
    refine Fin.lastCases ?_ (fun j=>?_) j
    · simp [F_apply,append,head,Function.update_of_ne (Fin.castSucc_ne_last i).symm,Function.update_of_ne (Fin.succ_ne_zero i).symm]
    · by_cases h:j=i
      · subst j;simp [F_apply,append,head]
      · have H1:j.castSucc≠i.castSucc:=fun E=>h (Fin.castSucc_injective _ E)
        have H2:j.succ≠i.succ:=fun E=>h (Fin.succ_injective _ E)
        simp [F_apply,append,head,Function.update_of_ne H1,Function.update_of_ne H2]

/-- Consequently every one-coordinate neighbor of an orbit state
is in an orbit of a one-coordinate neighbor of its representative. -/
theorem edit_orbit {n k:Nat} {s t:State n k} (h:(F n k).SameCycle s t)
    (i:Fin (n+1)) (a:Fin (k+1)):
    ∃ j b,(F n k).SameCycle (Function.update s j b) (Function.update t i a) := by
  obtain ⟨e,he⟩:=h.exists_nat_pow_eq
  rw [←he]
  clear he h t
  induction e generalizing i a with
  | zero=>simp;exact ⟨i,a,SameCycle.rfl⟩
  | succ e ih=>
    rw [pow_succ',mul_apply]
    obtain ⟨p,q,E⟩:=edit_step ((F n k^e) s) i a
    obtain ⟨j,b,H⟩:=ih p q
    exact ⟨j,b,E.symm ▸ H.apply_right⟩

theorem edit_boundary {n k:Nat} {S:Finset (State n k)}
    (stable:∀ x,F n k x∈S↔x∈S) {s:State n k}
    (hs:∀ i a,Function.update s i a∈S)
    {t:State n k} (h:(F n k).SameCycle s t)
    (i:Fin (n+1)) (a:Fin (k+1)) :
    Function.update t i a∈S := by
  obtain ⟨j,b,H⟩:=edit_orbit h i a
  exact (same_mem stable H).1 (hs j b)

theorem head_boundary {n k:Nat} {S C:Finset (State n k)}
    (stable:∀ x,F n k x∈S↔x∈S)
    (stableC:∀ x,F n k x∈C↔x∈C)
    (hh:∀ x∈C,∀ a,Function.update x 0 a∈S)
    {x:State n k} (hx:x∈C) (i:Fin (n+1)) (a:Fin (k+1)):
    Function.update x i a∈S := by
  have E:=GenericTerminal.rotate_edit x i a
  have Hx:(F n k^i.val) x∈C:=(same_mem stableC SameCycle.rfl.pow_right).1 hx
  have H:=hh _ Hx a
  rw [←E] at H
  exact (same_mem stable SameCycle.rfl.pow_right).2 H
end GenericOrbitEdits
#print axioms GenericOrbitEdits.edit_orbit
#print axioms GenericOrbitEdits.head_boundary
