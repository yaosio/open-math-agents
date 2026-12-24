import WeightedCutBudget
namespace SelectionProjection
open Finset
set_option maxHeartbeats 200000000

/-- A hypothetical biased selection strategy has just compared the
designated key x to retained key a and learned x<a. Fix x as the global
minimum. Its original one-unit low-marker penalty is now unavoidable,
and a second comparison involving x is necessary whenever a lies above
the selected answer. This transfers the first-marker gate to a biased
problem on one fewer key, even after an arbitrary unmarked prefix. -/
theorem Cut.marked_min_gate {n m:ℕ} (C:Cut n m)
    (x:Fin n) (a fallback:Fin m)
    (hD:C.D={x}) (hU:C.U=∅)
    (Q:Fin m→Fin m→Prop) (w₀:Fin m→ℕ)
    (hw₀:Function.Injective w₀) (hQ₀:∀i j,Q i j→w₀ i<w₀ j)
    (k b:ℕ) (hk:1≤k) (hkm:k<1+m) (t:Tree n)
    (hT:∀ v:Fin n→ℕ,Function.Injective v→
      (∀i j,((i=x∧j=C.embed a)∨(∃ u v,Q u v∧i=C.embed u∧j=C.embed v))→v i<v j)→
      rankCount v (t.run v)=k ∧
      (t.trace v).length+(if v x<v (t.run v) then 1 else 0)≤b):
    ∃ u:Tree m,∀ w:Fin m→ℕ,Function.Injective w→
      (∀i j,Q i j→w i<w j) → rankCount w (u.run w)=k-1 ∧
      (u.trace w).length+1+(if w (u.run w)<w a then 1 else 0)≤b := by
  classical
  let P:Fin n→Fin n→Prop:=fun i j=>(i=x∧j=C.embed a)∨
    (∃ u v,Q u v∧i=C.embed u∧j=C.embed v)
  have hx:x∈C.D:=by simp [hD]
  have hn (i:Fin m):C.embed i≠x:=by
    intro he
    exact (C.some_outside (C.ret i)).1 (he.symm ▸ hx)
  let z:=C.extend (fun i=>i.val) w₀
  have hz:Function.Injective z:=C.extend_injective (fun _ _ h=>Fin.ext h) hw₀
  have hzP:∀i j,P i j→z i<z j:=by
    intro i j hp
    rcases hp with ⟨rfl,rfl⟩|⟨u,v,huv,rfl,rfl⟩
    · exact C.D_below_keep _ _ hx (C.ret a)
    · exact (C.keep_order _ _ _ _ u v (C.ret u) (C.ret v)).mpr (hQ₀ u v huv)
  have hIdeal:∀i j,P i j→j∈C.D→i∈C.D:=by
    intro i j hp hj
    rcases hp with ⟨hi,rfl⟩|⟨u,v,_,hi,rfl⟩
    · exact False.elim ((C.some_outside (C.ret a)).1 hj)
    · exact False.elim ((C.some_outside (C.ret v)).1 hj)
  have hFilter:∀i j,P i j→i∈C.U→j∈C.U:=by simp [hU]
  have hQ:∀i j,P (C.embed i) (C.embed j)→Q i j:=by
    intro i j hp
    rcases hp with ⟨hi,_⟩|⟨u,v,hq,hi,hj⟩
    · exact False.elim (hn i hi)
    · have hi':i=u:=C.embed_injective hi
      have hj':j=v:=C.embed_injective hj
      simpa [hi',hj'] using hq
  have hkD:C.D.card≤k:=by simpa [hD] using hk
  have hkD':k<C.D.card+m:=by simpa [hD] using hkm
  let charge: (Fin n→ℕ)→Fin n→ℕ:=fun v r=>if v x<v r then 1 else 0
  let u:=t.project C.keep fallback (C.fixed z)
  refine ⟨u,?_⟩
  intro w hw hW
  have hh:=C.weighted_budget_projection P Q t z hz hzP hIdeal hFilter hQ k b
    hkD hkD' fallback charge hT w hw hW
  change rankCount w (u.run w)=k-C.D.card ∧
    (u.trace w).length+
      (lowerCharges P (C.extend z w) (C.embed (u.run w)) C.D).card+
      (upperCharges P (C.extend z w) (C.embed (u.run w)) C.U).card+
      charge (C.extend z w) (C.embed (u.run w))≤b at hh
  have hLow:C.extend z w x<C.extend z w (C.embed (u.run w)):=
    C.D_below_keep z w hx (C.ret (u.run w))
  have hCharge:charge (C.extend z w) (C.embed (u.run w))=1:=by simp [charge,hLow]
  rw [hCharge] at hh
  constructor
  · simpa [hD] using hh.1
  · by_cases ha:w (u.run w)<w a
    · have hV:C.extend z w (C.embed (u.run w))<C.extend z w (C.embed a):=
        (C.keep_order z w _ _ _ _ (C.ret (u.run w)) (C.ret a)).mpr ha
      have hX:x∈lowerCharges P (C.extend z w) (C.embed (u.run w)) C.D:=by
        simp only [lowerCharges,Finset.mem_filter]
        refine ⟨hx,?_⟩
        intro y hp
        rcases hp with ⟨_,rfl⟩|⟨j,l,_,he,_⟩
        · exact hV
        · exact False.elim (hn j he.symm)
      have hPos:=Finset.card_pos.mpr ⟨x,hX⟩
      simp only [ha,if_true]
      have :=hh.2
      omega
    · simp only [ha,if_false]
      have :=hh.2
      omega

#print axioms Cut.marked_min_gate
end SelectionProjection
