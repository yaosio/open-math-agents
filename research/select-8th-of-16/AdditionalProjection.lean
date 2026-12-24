import ProjectionExtension
namespace SelectionProjection
/-- Any distinct skipped oriented queries not eligible as either charged
kind add genuine independent cost to the projection. -/
theorem additional_skipped_count {n:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop)
    (v:Fin n→ℕ) (hv:Function.Injective v) (k:ℕ)
    (D U X Y:Finset (Fin n)) (hXD:X⊆D) (hYU:Y⊆U)
    (hP:∀i j,P i j→v i<v j)
    (hCorrect:∀w:Fin n→ℕ,Function.Injective w→(∀i j,P i j→w i<w j)→
      (Finset.univ.filter fun a=>w a<w (t.run w)).card=k)
    (hBelow:∀x∈D,v x<v (t.run v)) (hAbove:∀y∈U,v (t.run v)<v y)
    (hNoLower:∀x∈X,∀y,P x y→y∈U)
    (hNoUpper:∀x∈Y,∀y,P y x→y∈D)
    (E:Finset (Fin n×Fin n))
    (hExtra:∀s∈E,s∈t.orientedTrace v ∧ (s.1∈D∨s.2∈U) ∧
      ¬(s.1∈X∧s.2∉U) ∧ ¬(s.2∈Y∧s.1∉D)) :
    X.card+Y.card+E.card≤((t.orientedTrace v).filter fun a=>decide (a.1∈D∨a.2∈U)).length:=by
  classical
  have hL (x:X):∃y:Fin n,y∉U∧v x<v y∧((x.val,y)∈t.trace v∨(y,x.val)∈t.trace v):=
    forced_lower_comparison t P v hv k x.val U hP hCorrect (hBelow _ (hXD x.property)) hAbove (hNoLower _ x.property)
  have hR (x:Y):∃y:Fin n,y∉D∧v y<v x∧((x.val,y)∈t.trace v∨(y,x.val)∈t.trace v):=
    forced_upper_comparison t P v hv k x.val D hP hCorrect (hAbove _ (hYU x.property)) hBelow (hNoUpper _ x.property)
  let f (x:X):Fin n×Fin n:=(x.val,Classical.choose (hL x))
  let g (x:Y):Fin n×Fin n:=(Classical.choose (hR x),x.val)
  let A:=X.attach.image f
  let B:=Y.attach.image g
  have hf:Function.Injective f:=by
    intro a b h
    exact Subtype.ext (congrArg Prod.fst h)
  have hg:Function.Injective g:=by
    intro a b h
    exact Subtype.ext (congrArg Prod.snd h)
  have hCardA:A.card=X.card:=by unfold A;rw [Finset.card_image_of_injective _ hf,Finset.card_attach]
  have hCardB:B.card=Y.card:=by unfold B;rw [Finset.card_image_of_injective _ hg,Finset.card_attach]
  have hDis:Disjoint A B:=Finset.disjoint_left.mpr (by
    intro s hsA hsB
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hsA
    obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hsB
    have hEq:(f a).2=(g b).2:=congrArg Prod.snd (ha.trans hb.symm)
    have hN:Classical.choose (hL a)∉U:=(Classical.choose_spec (hL a)).1
    exact hN (by change Classical.choose (hL a)=b.val at hEq;rw [hEq];exact hYU b.property))
  let S:=((t.orientedTrace v).filter fun a=>decide (a.1∈D∨a.2∈U)).toFinset
  have hSub:A∪B⊆S:=by
    intro s hs
    rcases Finset.mem_union.mp hs with hs|hs
    · obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hs
      have h:=Classical.choose_spec (hL a)
      unfold S
      rw [List.mem_toFinset,List.mem_filter]
      refine ⟨oriented_mem t v h.2.1 h.2.2,?_⟩
      simp [f,hXD a.property]
    · obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hs
      have h:=Classical.choose_spec (hR b)
      unfold S
      rw [List.mem_toFinset,List.mem_filter]
      refine ⟨oriented_mem t v h.2.1 (h.2.2.symm),?_⟩
      simp [g,hYU b.property]
  have hEsub:E⊆S:=by
    intro s hs
    have h:=hExtra s hs
    unfold S
    rw [List.mem_toFinset,List.mem_filter]
    exact ⟨h.1,by simp [h.2.1]⟩
  have hEDis:Disjoint (A∪B) E:=Finset.disjoint_left.mpr (by
    intro s hs hE
    have h:=hExtra s hE
    rcases Finset.mem_union.mp hs with hs|hs
    · obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hs
      rw [←ha] at h
      exact h.2.2.1 ⟨a.property,(Classical.choose_spec (hL a)).1⟩
    · obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hs
      rw [←hb] at h
      exact h.2.2.2 ⟨b.property,(Classical.choose_spec (hR b)).1⟩)
  have hle:((A∪B)∪E).card≤S.card:=Finset.card_le_card (Finset.union_subset hSub hEsub)
  rw [Finset.card_union_of_disjoint hEDis,Finset.card_union_of_disjoint hDis,hCardA,hCardB] at hle
  exact hle.trans (List.toFinset_card_le _)
theorem additional_path_savings {n m:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop)
    (v:Fin n→ℕ) (hv:Function.Injective v) (k:ℕ)
    (D U X Y:Finset (Fin n)) (hXD:X⊆D) (hYU:Y⊆U)
    (hP:∀i j,P i j→v i<v j)
    (hCorrect:∀w:Fin n→ℕ,Function.Injective w→(∀i j,P i j→w i<w j)→
      (Finset.univ.filter fun a=>w a<w (t.run w)).card=k)
    (hBelow:∀x∈D,v x<v (t.run v)) (hAbove:∀y∈U,v (t.run v)<v y)
    (hNoLower:∀x∈X,∀y,P x y→y∈U)
    (hNoUpper:∀x∈Y,∀y,P y x→y∈D)
    (E:Finset (Fin n×Fin n))
    (hExtra:∀s∈E,s∈t.orientedTrace v ∧ (s.1∈D∨s.2∈U) ∧
      ¬(s.1∈X∧s.2∉U) ∧ ¬(s.2∈Y∧s.1∉D))
    (keep:Fin n→Option (Fin m)) (fallback:Fin m) (fixed:Fin n→Fin n→Bool) (w:Fin m→ℕ)
    (hDelete:∀i,i∈D∨i∈U→keep i=none)
    (hKeep:∀i j i' j',keep i=some i'→keep j=some j'→(v i<v j↔w i'<w j'))
    (hFixed:∀i j,(keep i=none∨keep j=none)→(v i<v j↔fixed i j=true)):
    ((t.project keep fallback fixed).trace w).length+X.card+Y.card+E.card≤(t.trace v).length:=by
  classical
  let f:Fin n×Fin n→Bool:=fun a=>(keep a.1).isSome&&(keep a.2).isSome
  have hCount:=additional_skipped_count t P v hv k D U X Y hXD hYU hP hCorrect hBelow hAbove hNoLower hNoUpper E hExtra
  have hBound:((t.orientedTrace v).filter fun a=>decide (a.1∈D∨a.2∈U)).length≤
      ((t.trace v).filter fun a=> !(f a)).length:=by
    unfold Tree.orientedTrace
    apply filtered_map_bound
    rintro ⟨i,j⟩ h
    by_cases hlt:v i<v j
    · simp [hlt] at h
      rcases h with hi|hj
      · simp [f,hDelete i (Or.inl hi)]
      · simp [f,hDelete j (Or.inr hj)]
    · simp [hlt] at h
      rcases h with hj|hi
      · simp [f,hDelete j (Or.inl hj)]
      · simp [f,hDelete i (Or.inr hi)]
  have hPart:=filter_complement_length (t.trace v) f
  have hProj:((t.project keep fallback fixed).trace w).length=((t.trace v).filter f).length:=
    (project_run_cost t keep fallback fixed v w hKeep hFixed).2
  omega


#print axioms additional_path_savings
end SelectionProjection

namespace SelectionProjection

/-- Fully quantified additional-query transfer. Any set of distinct
skipped queries that cannot be charged to the mandatory witnesses
adds its cardinality to the guaranteed depth savings. -/
theorem Cut.additional_projection {n m:ℕ} (C:Cut n m)
    (P:Fin n→Fin n→Prop) (Q:Fin m→Fin m→Prop) (t:Tree n)
    (z:Fin n→ℕ) (hz:Function.Injective z) (hzP:∀i j,P i j→z i<z j)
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

/-- A fixed first comparison on deleted keys can itself be an
additional wasted query. If its oriented pair is ineligible to satisfy
either lower/upper charge, the reduced problem must fit one fewer
comparison than the basic projection bound. -/
theorem Cut.fixed_extra_first {n m:ℕ} (C:Cut n m)
    (P:Fin n→Fin n→Prop) (Q:Fin m→Fin m→Prop) (a b':Tree n) (i j:Fin n) (hne:i≠j)
    (z:Fin n→ℕ) (hz:Function.Injective z) (hzP:∀x y,P x y→z x<z y)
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
  have hh:=C.additional_projection P Q (.cmp i j a b') z hz hzP hIdeal hFilter hQ k b hk hk'
    X Y hXD hYU hNoLower hNoUpper {p} hExtra fallback hT
  simpa using hh

#print axioms Cut.additional_projection
#print axioms Cut.fixed_extra_first
end SelectionProjection

namespace SelectionProjection

def constrain {n:ℕ} (P:Fin n→Fin n→Prop) (i j:Fin n) (x y:Fin n):Prop:=
  P x y∨(x=i∧y=j)

theorem selectsWithin_children {n:ℕ} (P:Fin n→Fin n→Prop)
    (i j:Fin n) (a b:Tree n) (k d:ℕ)
    (h:selectsWithin (.cmp i j a b) P k d):
    selectsWithin a (constrain P i j) k (d-1) ∧
    selectsWithin b (constrain P j i) k (d-1):=by
  constructor
  · intro v hv hP
    have hij:v i<v j:=hP i j (Or.inr ⟨rfl,rfl⟩)
    obtain ⟨hr,hb⟩:=h v hv (fun x y hxy=>hP x y (Or.inl hxy))
    simp only [Tree.run,Tree.trace,hij,if_true,List.length_cons] at hr hb
    exact ⟨hr,by omega⟩
  · intro v hv hP
    have hji:v j<v i:=hP j i (Or.inr ⟨rfl,rfl⟩)
    have hn:¬v i<v j:=by omega
    obtain ⟨hr,hb⟩:=h v hv (fun x y hxy=>hP x y (Or.inl hxy))
    simp only [Tree.run,Tree.trace,hn,if_false,List.length_cons] at hr hb
    exact ⟨hr,by omega⟩

/-- A retained first comparison consumes one unit of the projected
budget on each of its two possible outcomes. This is the other half of
tight-cut first-move propagation; it is valid even for an arbitrary
initial relation and path budget rather than syntactic height. -/
theorem Cut.retained_first_children {n m:ℕ} (C:Cut n m)
    (P:Fin n→Fin n→Prop) (Q:Fin m→Fin m→Prop) (a b':Tree n) (i j:Fin n)
    (z:Fin n→ℕ) (hz:Function.Injective z) (hzP:∀x y,P x y→z x<z y)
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
  have h:=C.adversarial_projection P Q (.cmp i j a b') z hz hzP hIdeal hFilter hQ k b hk hk'
    X Y hXD hYU hNoLower hNoUpper fallback hT
  simp only [Tree.project,hi,hj] at h
  exact selectsWithin_children Q i' j' _ _ _ _ h

#print axioms Cut.retained_first_children
end SelectionProjection
