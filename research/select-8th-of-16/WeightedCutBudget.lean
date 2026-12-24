import WeightedProjection
namespace SelectionProjection
open Finset
theorem Cut.weighted_budget_projection {n m:ℕ} (C:Cut n m)
    (P:Fin n→Fin n→Prop) (Q:Fin m→Fin m→Prop) (t:Tree n)
    (z:Fin n→ℕ) (hz:Function.Injective z) (hzP:∀i j,P i j→z i<z j)
    (hIdeal:∀i j,P i j→j∈C.D→i∈C.D)
    (hFilter:∀i j,P i j→i∈C.U→j∈C.U)
    (hQ:∀i j,P (C.embed i) (C.embed j)→Q i j)
    (k b:ℕ) (hk:C.D.card≤k) (hk':k<C.D.card+m)
    (fallback:Fin m) (charge:(Fin n→ℕ)→Fin n→ℕ)
    (hT:∀ v : Fin n→ℕ, Function.Injective v→(∀i j,P i j→v i<v j)→
      rankCount v (t.run v)=k ∧ (t.trace v).length+charge v (t.run v)≤b)
    (w:Fin m→ℕ) (hw:Function.Injective w) (hW:∀i j,Q i j→w i<w j):
    let u := t.project C.keep fallback (C.fixed z)
    let v := C.extend z w
    rankCount w (u.run w)=k-C.D.card ∧
    (u.trace w).length +
      (lowerCharges P v (C.embed (u.run w)) C.D).card +
      (upperCharges P v (C.embed (u.run w)) C.U).card + charge v (C.embed (u.run w)) ≤ b := by
  classical
  let u:=t.project C.keep fallback (C.fixed z)
  let v:=C.extend z w
  have hv:Function.Injective v:=C.extend_injective hz hw
  have hP:∀i j,P i j→v i<v j:=C.extend_respects P Q z w hIdeal hFilter hQ hzP hW
  obtain ⟨hRank,hBudget⟩:=hT v hv hP
  change rankCount v (t.run v)=k at hRank
  have hKe:C.keep (t.run v)≠none:=by
    intro hNone
    rcases C.none_in_blocks hNone with hD|hU
    · have hh:=C.rank_D_lt z w hD
      change rankCount v (t.run v)<C.D.card at hh
      omega
    · have hh:=C.rank_U_ge z w hU
      change C.D.card+m≤rankCount v (t.run v) at hh
      omega
  obtain ⟨j,hj⟩ : ∃j,C.keep (t.run v)=some j := by
    cases h:C.keep (t.run v) with
    | none=>exact False.elim (hKe h)
    | some j=>exact ⟨j,rfl⟩
  have hRun:u.run w=j:=by
    change (t.project C.keep fallback (C.fixed z)).run w=j
    rw [(project_run_cost t C.keep fallback (C.fixed z) v w (C.keep_order z w) (C.fixed_order z w)).1,hj]
    rfl
  have hE:C.embed (u.run w)=t.run v:=by rw [hRun];exact C.back _ _ hj
  have hR:=C.rank_keep z w hj
  change rankCount v (t.run v)=C.D.card+rankCount w j at hR
  let X:=lowerCharges P v (t.run v) C.D
  let Y:=upperCharges P v (t.run v) C.U
  have hXD:X⊆C.D:=by intro x hx; exact (Finset.mem_filter.mp hx).1
  have hYU:Y⊆C.U:=by intro x hx; exact (Finset.mem_filter.mp hx).1
  have hNoLower:∀x∈X,∀y,P x y→v (t.run v)<v y:=by
    intro x hx;exact (Finset.mem_filter.mp hx).2
  have hNoUpper:∀x∈Y,∀y,P y x→v y<v (t.run v):=by
    intro x hx;exact (Finset.mem_filter.mp hx).2
  have hDel:∀i,i∈C.D∨i∈C.U→C.keep i=none:=by
    intro i hi;rcases hi with hD|hU
    · exact C.keep_none_D hD
    · exact C.keep_none_U hU
  have hSave:=weighted_path_savings t P v hv k C.D C.U X Y hXD hYU hP
    (fun a ha h=> (hT a ha h).1)
    (fun x hx=>C.D_below_keep z w hx hj)
    (fun y hy=>C.keep_below_U z w hj hy)
    hNoLower hNoUpper C.keep fallback (C.fixed z) w hDel (C.keep_order z w) (C.fixed_order z w)
  change rankCount w (u.run w)=k-C.D.card ∧
    (u.trace w).length+(lowerCharges P v (C.embed (u.run w)) C.D).card+
      (upperCharges P v (C.embed (u.run w)) C.U).card + charge v (C.embed (u.run w))≤b
  constructor
  · rw [hRun];omega
  · rw [hE]
    change (u.trace w).length+X.card+Y.card+charge v (t.run v)≤b
    change (u.trace w).length+X.card+Y.card≤(t.trace v).length at hSave
    omega

#print axioms Cut.weighted_budget_projection
end SelectionProjection
