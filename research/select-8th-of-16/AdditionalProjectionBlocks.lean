import AdditionalProjection
import BlockProjection
namespace SelectionProjection
theorem Cut.additional_projection_blocks {n m:ℕ} (C:Cut n m)
    (P:Fin n→Fin n→Prop) (Q:Fin m→Fin m→Prop) (t:Tree n)
    (z:Fin n→ℕ) (hz:Function.Injective z) (hzP:∀i j,P i j→(i∈C.D∧j∈C.D)∨(i∈C.U∧j∈C.U)→z i<z j)
    (hIdeal:∀i j,P i j→j∈C.D→i∈C.D)
    (hFilter:∀i j,P i j→i∈C.U→j∈C.U)
    (hQ:∀i j,P (C.embed i) (C.embed j)→Q i j)
    (k b:ℕ) (hk:C.D.card≤k) (hk':k<C.D.card+m)
    (X Y:Finset (Fin n)) (hXD:X⊆C.D) (hYU:Y⊆C.U)
    (hNoLower:∀x∈X,∀y,P x y→y∈C.U)
    (hNoUpper:∀x∈Y,∀y,P y x→y∈C.D)
    (E:Finset (Fin n×Fin n))
    (hExtra:∀w:Fin m→ℕ,Function.Injective w→(∀i j,Q i j→w i<w j)→
      ∀s∈E,s∈t.orientedTrace (C.extend z w) ∧ (s.1∈C.D∨s.2∈C.U) ∧
      ¬(s.1∈X∧s.2∉C.U) ∧ ¬(s.2∈Y∧s.1∉C.D))
    (fallback:Fin m) (hT:selectsWithin t P k b):
    selectsWithin (t.project C.keep fallback (C.fixed z)) Q (k-C.D.card) (b-(X.card+Y.card+E.card)):=by
  intro w hw hW
  let v:=C.extend z w
  have hv:Function.Injective v:=C.extend_injective hz hw
  have hP:∀i j,P i j→v i<v j:=C.extend_respects_blocks P Q z w hIdeal hFilter hQ hzP hW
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
  have hRun:(t.project C.keep fallback (C.fixed z)).run w=j:=by
    rw [(project_run_cost t C.keep fallback (C.fixed z) v w (C.keep_order z w) (C.fixed_order z w)).1,hj]
    rfl
  have hR:=C.rank_keep z w hj
  change rankCount v (t.run v)=C.D.card+rankCount w j at hR
  have hDel:∀i,i∈C.D∨i∈C.U→C.keep i=none:=by
    intro i hi;rcases hi with hD|hU
    · exact C.keep_none_D hD
    · exact C.keep_none_U hU
  have hSave:=additional_path_savings t P v hv k C.D C.U X Y hXD hYU hP
    (fun a ha h=> (hT a ha h).1)
    (fun x hx=>C.D_below_keep z w hx hj)
    (fun y hy=>C.keep_below_U z w hj hy)
    hNoLower hNoUpper E (hExtra w hw hW) C.keep fallback (C.fixed z) w hDel (C.keep_order z w) (C.fixed_order z w)
  constructor
  · rw [hRun]
    change rankCount w j=k-C.D.card
    omega
  · omega

theorem Cut.fixed_extra_first_blocks {n m:ℕ} (C:Cut n m)
    (P:Fin n→Fin n→Prop) (Q:Fin m→Fin m→Prop) (a b':Tree n) (i j:Fin n) (hne:i≠j)
    (z:Fin n→ℕ) (hz:Function.Injective z) (hzP:∀x y,P x y→(x∈C.D∧y∈C.D)∨(x∈C.U∧y∈C.U)→z x<z y)
    (hIdeal:∀x y,P x y→y∈C.D→x∈C.D)
    (hFilter:∀x y,P x y→x∈C.U→y∈C.U)
    (hQ:∀x y,P (C.embed x) (C.embed y)→Q x y)
    (k b:ℕ) (hk:C.D.card≤k) (hk':k<C.D.card+m)
    (X Y:Finset (Fin n)) (hXD:X⊆C.D) (hYU:Y⊆C.U)
    (hNoLower:∀x∈X,∀y,P x y→y∈C.U)
    (hNoUpper:∀x∈Y,∀y,P y x→y∈C.D)
    (hDel:C.keep i=none∨C.keep j=none)
    (p:Fin n×Fin n) (hp:p=if C.fixed z i j then (i,j) else (j,i))
    (hSkip:p.1∈C.D∨p.2∈C.U)
    (hNoX:¬(p.1∈X∧p.2∉C.U)) (hNoY:¬(p.2∈Y∧p.1∉C.D))
    (fallback:Fin m) (hT:selectsWithin (.cmp i j a b') P k b):
    selectsWithin ((Tree.cmp i j a b').project C.keep fallback (C.fixed z)) Q (k-C.D.card) (b-(X.card+Y.card+1)):=by
  classical
  have hExtra:∀w:Fin m→ℕ,Function.Injective w→(∀x y,Q x y→w x<w y)→
      ∀s∈({p}:Finset (Fin n×Fin n)),s∈(Tree.cmp i j a b').orientedTrace (C.extend z w) ∧
        (s.1∈C.D∨s.2∈C.U) ∧ ¬(s.1∈X∧s.2∉C.U) ∧ ¬(s.2∈Y∧s.1∉C.D):=by
    intro w hw hW s hs
    have hsp:s=p:=Finset.mem_singleton.mp hs
    subst s
    refine ⟨?_,hSkip,hNoX,hNoY⟩
    have htrace:(i,j)∈(Tree.cmp i j a b').trace (C.extend z w):=by simp [Tree.trace]
    by_cases h:C.fixed z i j=true
    · have hL: C.extend z w i<C.extend z w j:=(C.fixed_order z w i j hDel).mpr h
      simp [h] at hp
      rw [hp]
      exact oriented_mem _ _ hL (Or.inl htrace)
    · have hN:¬C.extend z w i<C.extend z w j:=fun hh=>h ((C.fixed_order z w i j hDel).mp hh)
      have hv:=C.extend_injective hz hw
      have hNe:C.extend z w i≠C.extend z w j:=fun he=>hne (hv he)
      have hR:C.extend z w j<C.extend z w i:=by omega
      have hF:C.fixed z i j=false:=Bool.eq_false_iff.mpr h
      simp [hF] at hp
      rw [hp]
      exact oriented_mem _ _ hR (Or.inr htrace)
  have hh:=C.additional_projection_blocks P Q (.cmp i j a b') z hz hzP hIdeal hFilter hQ k b hk hk'
    X Y hXD hYU hNoLower hNoUpper {p} hExtra fallback hT
  simpa using hh

theorem Cut.retained_first_children_blocks {n m:ℕ} (C:Cut n m)
    (P:Fin n→Fin n→Prop) (Q:Fin m→Fin m→Prop) (a b':Tree n) (i j:Fin n)
    (z:Fin n→ℕ) (hz:Function.Injective z) (hzP:∀x y,P x y→(x∈C.D∧y∈C.D)∨(x∈C.U∧y∈C.U)→z x<z y)
    (hIdeal:∀x y,P x y→y∈C.D→x∈C.D)
    (hFilter:∀x y,P x y→x∈C.U→y∈C.U)
    (hQ:∀x y,P (C.embed x) (C.embed y)→Q x y)
    (k b:ℕ) (hk:C.D.card≤k) (hk':k<C.D.card+m)
    (X Y:Finset (Fin n)) (hXD:X⊆C.D) (hYU:Y⊆C.U)
    (hNoLower:∀x∈X,∀y,P x y→y∈C.U)
    (hNoUpper:∀x∈Y,∀y,P y x→y∈C.D)
    (i' j':Fin m) (hi:C.keep i=some i') (hj:C.keep j=some j')
    (fallback:Fin m) (hT:selectsWithin (.cmp i j a b') P k b):
    selectsWithin (a.project C.keep fallback (C.fixed z)) (constrain Q i' j')
        (k-C.D.card) (b-(X.card+Y.card)-1) ∧
    selectsWithin (b'.project C.keep fallback (C.fixed z)) (constrain Q j' i')
        (k-C.D.card) (b-(X.card+Y.card)-1):=by
  have h:=C.adversarial_projection_blocks P Q (.cmp i j a b') z hz hzP hIdeal hFilter hQ k b hk hk'
    X Y hXD hYU hNoLower hNoUpper fallback hT
  simp only [Tree.project,hi,hj] at h
  exact selectsWithin_children Q i' j' _ _ _ _ h

#print axioms Cut.fixed_extra_first_blocks
#print axioms Cut.retained_first_children_blocks
end SelectionProjection
