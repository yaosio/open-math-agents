import RankedProjection
namespace SelectionProjection
/-- The charged deletions need not be fixed in advance. A path-dependent
 set of witnesses may be chosen according to the actual rank, provided
 its size is uniformly bounded below. -/
theorem adaptive_ranked_skipped_count {n:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop)
    (v:Fin n→ℕ) (hv:Function.Injective v) (k:ℕ)
    (D U X Y:Finset (Fin n)) (hXD:X⊆D) (hYU:Y⊆U)
    (hP:∀i j,P i j→v i<v j)
    (hCorrect:∀w:Fin n→ℕ,Function.Injective w→(∀i j,P i j→w i<w j)→
      (Finset.univ.filter fun a=>w a<w (t.run w)).card=k)
    (hBelow:∀x∈D,v x<v (t.run v)) (hAbove:∀y∈U,v (t.run v)<v y)
    (hNoLower:∀x∈X,∀y,P x y→v (t.run v)<v y)
    (hNoUpper:∀x∈Y,∀y,P y x→v y<v (t.run v))
    (E:Finset (Fin n×Fin n))
    (hExtra:∀s∈E,s∈t.orientedTrace v ∧ (s.1∈D∨s.2∈U) ∧
      ¬(s.1∈X∧v s.2≤v (t.run v)) ∧ ¬(s.2∈Y∧v (t.run v)≤v s.1)) :
    X.card+Y.card+E.card≤((t.orientedTrace v).filter fun a=>decide (a.1∈D∨a.2∈U)).length:=by
  classical
  let upper := Finset.univ.filter (fun y : Fin n => v (t.run v)<v y)
  let lower := Finset.univ.filter (fun y : Fin n => v y<v (t.run v))
  have hL (x:X):∃y:Fin n,v y≤v (t.run v)∧v x<v y∧((x.val,y)∈t.trace v∨(y,x.val)∈t.trace v):=by
    obtain ⟨y,hy,hxy,ht⟩ := forced_lower_comparison t P v hv k x.val upper hP hCorrect
      (hBelow _ (hXD x.property))
      (fun j hj => by simpa [upper] using hj)
      (fun j hj => by simp [upper,hNoLower _ x.property _ hj])
    exact ⟨y,by simpa [upper,not_lt] using hy,hxy,ht⟩
  have hR (x:Y):∃y:Fin n,v (t.run v)≤v y∧v y<v x∧((x.val,y)∈t.trace v∨(y,x.val)∈t.trace v):=by
    obtain ⟨y,hy,hyx,ht⟩ := forced_upper_comparison t P v hv k x.val lower hP hCorrect
      (hAbove _ (hYU x.property))
      (fun j hj => by simpa [lower] using hj)
      (fun j hj => by simp [lower,hNoUpper _ x.property _ hj])
    exact ⟨y,by simpa [lower,not_lt] using hy,hyx,ht⟩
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
    have hN:v (Classical.choose (hL a))≤v (t.run v):=(Classical.choose_spec (hL a)).1
    change Classical.choose (hL a)=b.val at hEq
    rw [hEq] at hN
    have hlt:=hAbove b.val (hYU b.property)
    omega)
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
theorem adaptive_ranked_path_savings {n m:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop)
    (v:Fin n→ℕ) (hv:Function.Injective v) (k:ℕ)
    (D U X Y:Finset (Fin n)) (hXD:X⊆D) (hYU:Y⊆U)
    (hP:∀i j,P i j→v i<v j)
    (hCorrect:∀w:Fin n→ℕ,Function.Injective w→(∀i j,P i j→w i<w j)→
      (Finset.univ.filter fun a=>w a<w (t.run w)).card=k)
    (hBelow:∀x∈D,v x<v (t.run v)) (hAbove:∀y∈U,v (t.run v)<v y)
    (hNoLower:∀x∈X,∀y,P x y→v (t.run v)<v y)
    (hNoUpper:∀x∈Y,∀y,P y x→v y<v (t.run v))
    (E:Finset (Fin n×Fin n))
    (hExtra:∀s∈E,s∈t.orientedTrace v ∧ (s.1∈D∨s.2∈U) ∧
      ¬(s.1∈X∧v s.2≤v (t.run v)) ∧ ¬(s.2∈Y∧v (t.run v)≤v s.1))
    (keep:Fin n→Option (Fin m)) (fallback:Fin m) (fixed:Fin n→Fin n→Bool) (w:Fin m→ℕ)
    (hDelete:∀i,i∈D∨i∈U→keep i=none)
    (hKeep:∀i j i' j',keep i=some i'→keep j=some j'→(v i<v j↔w i'<w j'))
    (hFixed:∀i j,(keep i=none∨keep j=none)→(v i<v j↔fixed i j=true)):
    ((t.project keep fallback fixed).trace w).length+X.card+Y.card+E.card≤(t.trace v).length:=by
  classical
  let f:Fin n×Fin n→Bool:=fun a=>(keep a.1).isSome&&(keep a.2).isSome
  have hCount:=adaptive_ranked_skipped_count t P v hv k D U X Y hXD hYU hP hCorrect hBelow hAbove hNoLower hNoUpper E hExtra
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


theorem Cut.adaptive_ranked_projection {n m:ℕ} (C:Cut n m)
    (P:Fin n→Fin n→Prop) (Q:Fin m→Fin m→Prop) (t:Tree n)
    (z:Fin n→ℕ) (hz:Function.Injective z) (hzP:∀i j,P i j→z i<z j)
    (hIdeal:∀i j,P i j→j∈C.D→i∈C.D)
    (hFilter:∀i j,P i j→i∈C.U→j∈C.U)
    (hQ:∀i j,P (C.embed i) (C.embed j)→Q i j)
    (k b:ℕ) (hk:C.D.card≤k) (hk':k<C.D.card+m)
    (s:ℕ)
    (hWitness:∀w:Fin m→ℕ,Function.Injective w→(∀i j,Q i j→w i<w j)→
      ∃ (X Y:Finset (Fin n)) (E:Finset (Fin n×Fin n)),
        X⊆C.D ∧ Y⊆C.U ∧ s≤X.card+Y.card+E.card ∧
        (∀x∈X,∀y,P x y→(C.extend z w) (t.run (C.extend z w))<(C.extend z w) y) ∧
        (∀x∈Y,∀y,P y x→(C.extend z w) y<(C.extend z w) (t.run (C.extend z w))) ∧
        (∀a∈E,a∈t.orientedTrace (C.extend z w) ∧ (a.1∈C.D∨a.2∈C.U) ∧
          ¬(a.1∈X∧(C.extend z w) a.2≤(C.extend z w) (t.run (C.extend z w))) ∧
          ¬(a.2∈Y∧(C.extend z w) (t.run (C.extend z w))≤(C.extend z w) a.1)))
    (fallback:Fin m) (hT:selectsWithin t P k b):
    selectsWithin (t.project C.keep fallback (C.fixed z)) Q (k-C.D.card) (b-s):=by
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
  obtain ⟨X,Y,E,hXD,hYU,hs,hNoLower,hNoUpper,hExtra⟩:=hWitness w hw hW
  have hSave:=adaptive_ranked_path_savings t P v hv k C.D C.U X Y hXD hYU hP
    (fun a ha h=> (hT a ha h).1)
    (fun x hx=>C.D_below_keep z w hx hj)
    (fun y hy=>C.keep_below_U z w hj hy)
    hNoLower hNoUpper E hExtra C.keep fallback (C.fixed z) w hDel (C.keep_order z w) (C.fixed_order z w)
  constructor
  · rw [hRun]
    change rankCount w j=k-C.D.card
    omega
  · omega

#print axioms adaptive_ranked_skipped_count
#print axioms Cut.adaptive_ranked_projection
end SelectionProjection
