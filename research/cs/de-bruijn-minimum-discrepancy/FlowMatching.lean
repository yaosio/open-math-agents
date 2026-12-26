import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace FlowMatching

variable {E V : Type*} [Fintype E] [DecidableEq V]

/-- Every balanced finite directed multigraph has a successor permutation
    of its edge instances, and conversely.  Parallel edges are allowed. -/
theorem balance_iff_successor (src dst : E → V) :
    (∀ v, Fintype.card {e : E // src e = v} =
          Fintype.card {e : E // dst e = v}) ↔
      ∃ p : Equiv.Perm E, ∀ e, src (p e) = dst e := by
  classical
  constructor
  · intro h
    let pair (v : V) : {e : E // dst e = v} ≃ {e : E // src e = v} :=
      Fintype.equivOfCardEq (h v).symm
    let a : E ≃ (Σ v : V, {e : E // dst e = v}) :=
      { toFun := fun e => ⟨dst e, e, rfl⟩
        invFun := fun x => x.2.1
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨v,e,he⟩; subst v; rfl }
    let b : E ≃ (Σ v : V, {e : E // src e = v}) :=
      { toFun := fun e => ⟨src e, e, rfl⟩
        invFun := fun x => x.2.1
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨v,e,he⟩; subst v; rfl }
    let p := a.trans ((Equiv.sigmaCongrRight pair).trans b.symm)
    refine ⟨p, ?_⟩
    intro e
    exact (pair (dst e) ⟨e,rfl⟩).2
  · rintro ⟨p,h⟩ v
    apply Fintype.card_congr
    refine
      { toFun := fun e => ⟨p.symm e, ?_⟩
        invFun := fun e => ⟨p e, ?_⟩
        left_inv := fun e => Subtype.ext (p.apply_symm_apply e)
        right_inv := fun e => Subtype.ext (p.symm_apply_apply e) }
    · rw [←h (p.symm e), p.apply_symm_apply, e.2]
    · rw [h, e.2]

end FlowMatching
#print axioms FlowMatching.balance_iff_successor
