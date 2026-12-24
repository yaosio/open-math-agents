import ProjectionExtension
namespace SelectionProjection
/-- Input-dependent stronger charging; the chosen keys need only lack
a known successor at or below the actual answer (dually predecessor). -/
theorem weighted_skipped_count {n:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop)
    (v:Fin n→ℕ) (hv:Function.Injective v) (k:ℕ)
    (D U X Y:Finset (Fin n)) (hXD:X⊆D) (hYU:Y⊆U)
    (hP:∀i j,P i j→v i<v j)
    (hCorrect:∀w:Fin n→ℕ,Function.Injective w→(∀i j,P i j→w i<w j)→
      (Finset.univ.filter fun a=>w a<w (t.run w)).card=k)
    (hBelow:∀x∈D,v x<v (t.run v)) (hAbove:∀y∈U,v (t.run v)<v y)
    (hNoLower:∀x∈X,∀y,P x y→v (t.run v)<v y)
    (hNoUpper:∀x∈Y,∀y,P y x→v y<v (t.run v)):
    X.card+Y.card≤((t.orientedTrace v).filter fun a=>decide (a.1∈D∨a.2∈U)).length:=by
  classical
  let Hi:=Finset.univ.filter fun y=>v (t.run v)<v y
  let Lo:=Finset.univ.filter fun y=>v y<v (t.run v)
  have hHi:∀y∈Hi,v (t.run v)<v y:=by simp [Hi]
  have hLo:∀y∈Lo,v y<v (t.run v):=by simp [Lo]
  have hL (x:X):∃y:Fin n,y∉Hi∧v x<v y∧((x.val,y)∈t.trace v∨(y,x.val)∈t.trace v):=
    forced_lower_comparison t P v hv k x.val Hi hP hCorrect (hBelow _ (hXD x.property)) hHi (by intro y hy; simp [Hi,hNoLower _ x.property _ hy])
  have hR (x:Y):∃y:Fin n,y∉Lo∧v y<v x∧((x.val,y)∈t.trace v∨(y,x.val)∈t.trace v):=
    forced_upper_comparison t P v hv k x.val Lo hP hCorrect (hAbove _ (hYU x.property)) hLo (by intro y hy; simp [Lo,hNoUpper _ x.property _ hy])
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
    have hN:Classical.choose (hL a)∉Hi:=(Classical.choose_spec (hL a)).1
    exact hN (by change Classical.choose (hL a)=b.val at hEq;rw [hEq];simp [Hi,hAbove _ (hYU b.property)]))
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
  have hle: (A∪B).card≤S.card:=Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDis,hCardA,hCardB] at hle
  exact hle.trans (List.toFinset_card_le _)

theorem weighted_path_savings {n m:ℕ} (t:Tree n) (P:Fin n→Fin n→Prop)
    (v:Fin n→ℕ) (hv:Function.Injective v) (k:ℕ)
    (D U X Y:Finset (Fin n)) (hXD:X⊆D) (hYU:Y⊆U)
    (hP:∀i j,P i j→v i<v j)
    (hCorrect:∀w:Fin n→ℕ,Function.Injective w→(∀i j,P i j→w i<w j)→
      (Finset.univ.filter fun a=>w a<w (t.run w)).card=k)
    (hBelow:∀x∈D,v x<v (t.run v)) (hAbove:∀y∈U,v (t.run v)<v y)
    (hNoLower:∀x∈X,∀y,P x y→v (t.run v)<v y)
    (hNoUpper:∀x∈Y,∀y,P y x→v y<v (t.run v))
    (keep:Fin n→Option (Fin m)) (fallback:Fin m) (fixed:Fin n→Fin n→Bool) (w:Fin m→ℕ)
    (hDelete:∀i,i∈D∨i∈U→keep i=none)
    (hKeep:∀i j i' j',keep i=some i'→keep j=some j'→(v i<v j↔w i'<w j'))
    (hFixed:∀i j,(keep i=none∨keep j=none)→(v i<v j↔fixed i j=true)):
    ((t.project keep fallback fixed).trace w).length+X.card+Y.card≤(t.trace v).length:=by
  classical
  let f:Fin n×Fin n→Bool:=fun a=>(keep a.1).isSome&&(keep a.2).isSome
  have hCount:=weighted_skipped_count t P v hv k D U X Y hXD hYU hP hCorrect hBelow hAbove hNoLower hNoUpper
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


#print axioms weighted_skipped_count
#print axioms weighted_path_savings
end SelectionProjection

namespace SelectionProjection

noncomputable def lowerCharges {n : ℕ} (P : Fin n → Fin n → Prop)
    (v : Fin n → ℕ) (e : Fin n) (D : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact D.filter fun x => ∀y, P x y → v e < v y

noncomputable def upperCharges {n : ℕ} (P : Fin n → Fin n → Prop)
    (v : Fin n → ℕ) (e : Fin n) (U : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact U.filter fun x => ∀y, P y x → v y < v e

/-- Stronger transfer: each retained input incurs an explicit penalty,
not necessarily the same on every path. The penalty depends only on
the rank partition, not the ordering within its three blocks. -/
theorem Cut.weighted_adversarial_projection {n m:ℕ} (C:Cut n m)
    (P:Fin n→Fin n→Prop) (Q:Fin m→Fin m→Prop) (t:Tree n)
    (z:Fin n→ℕ) (hz:Function.Injective z) (hzP:∀i j,P i j→z i<z j)
    (hIdeal:∀i j,P i j→j∈C.D→i∈C.D)
    (hFilter:∀i j,P i j→i∈C.U→j∈C.U)
    (hQ:∀i j,P (C.embed i) (C.embed j)→Q i j)
    (k b:ℕ) (hk:C.D.card≤k) (hk':k<C.D.card+m)
    (fallback:Fin m) (hT:selectsWithin t P k b)
    (w:Fin m→ℕ) (hw:Function.Injective w) (hW:∀i j,Q i j→w i<w j):
    let u := t.project C.keep fallback (C.fixed z)
    let v := C.extend z w
    rankCount w (u.run w)=k-C.D.card ∧
    (u.trace w).length +
      (lowerCharges P v (C.embed (u.run w)) C.D).card +
      (upperCharges P v (C.embed (u.run w)) C.U).card ≤ b := by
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
      (upperCharges P v (C.embed (u.run w)) C.U).card≤b
  constructor
  · rw [hRun];omega
  · rw [hE]
    change (u.trace w).length+X.card+Y.card≤b
    change (u.trace w).length+X.card+Y.card≤(t.trace v).length at hSave
    omega

#print axioms Cut.weighted_adversarial_projection
end SelectionProjection
