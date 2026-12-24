import ProjectionExtension
namespace SelectionProjection
/-- Only relations within the two deleted blocks need their supplied
linear order respected. Retained relations are handled by Q, and cross
relations by ideal and filter conditions. -/
theorem Cut.extend_respects_blocks {n m:ℕ} (C:Cut n m) (P:Fin n→Fin n→Prop)
    (Q:Fin m→Fin m→Prop) (z:Fin n→ℕ) (w:Fin m→ℕ)
    (hIdeal:∀i j,P i j→j∈C.D→i∈C.D)
    (hFilter:∀i j,P i j→i∈C.U→j∈C.U)
    (hQ:∀i j,P (C.embed i) (C.embed j)→Q i j)
    (hz:∀i j,P i j→(i∈C.D∧j∈C.D)∨(i∈C.U∧j∈C.U)→z i<z j) (hw:∀i j,Q i j→w i<w j):
    ∀i j,P i j→C.extend z w i<C.extend z w j:=by
  intro i j h
  cases hi:C.keep i <;> cases hj:C.keep j
  · rcases C.none_in_blocks hi with hD|hU <;> rcases C.none_in_blocks hj with hD'|hU'
    · rw [C.extend_D z w hD,C.extend_D z w hD'];exact hz _ _ h (Or.inl ⟨hD,hD'⟩)
    · exact C.D_below_U z w hD hU'
    · exact False.elim (C.disjoint_UD hU (hIdeal i j h hD'))
    · rw [C.extend_U z w hU,C.extend_U z w hU']
      have :=hz i j h (Or.inr ⟨hU,hU'⟩)
      omega
  · rcases C.none_in_blocks hi with hD|hU
    · exact C.D_below_keep z w hD hj
    · exact False.elim ((C.some_outside hj).2 (hFilter i j h hU))
  · rcases C.none_in_blocks hj with hD|hU
    · exact False.elim ((C.some_outside hi).1 (hIdeal i j h hD))
    · exact C.keep_below_U z w hi hU
  · rename_i i' j'
    apply (C.keep_order z w i j i' j' hi hj).mpr
    apply hw i' j'
    apply hQ i' j'
    rwa [C.back i i' hi,C.back j j' hj]

theorem Cut.adversarial_projection_blocks {n m:ℕ} (C:Cut n m)
    (P:Fin n→Fin n→Prop) (Q:Fin m→Fin m→Prop) (t:Tree n)
    (z:Fin n→ℕ) (hz:Function.Injective z) (hzP:∀i j,P i j→(i∈C.D∧j∈C.D)∨(i∈C.U∧j∈C.U)→z i<z j)
    (hIdeal:∀i j,P i j→j∈C.D→i∈C.D)
    (hFilter:∀i j,P i j→i∈C.U→j∈C.U)
    (hQ:∀i j,P (C.embed i) (C.embed j)→Q i j)
    (k b:ℕ) (hk:C.D.card≤k) (hk':k<C.D.card+m)
    (X Y:Finset (Fin n)) (hXD:X⊆C.D) (hYU:Y⊆C.U)
    (hNoLower:∀x∈X,∀y,P x y→y∈C.U)
    (hNoUpper:∀x∈Y,∀y,P y x→y∈C.D)
    (fallback:Fin m) (hT:selectsWithin t P k b):
    selectsWithin (t.project C.keep fallback (C.fixed z)) Q (k-C.D.card) (b-(X.card+Y.card)):=by
  apply transfer_of_extensions t P Q k (k-C.D.card) b C.D C.U X Y hXD hYU hNoLower hNoUpper C.keep fallback (C.fixed z) _ hT
  · intro w hw hW
    refine ⟨C.extend z w,C.extend_injective hz hw,C.extend_respects_blocks P Q z w hIdeal hFilter hQ hzP hW,
      C.keep_order z w,C.fixed_order z w,?_⟩
    intro e he
    change rankCount (C.extend z w) e=k at he
    cases hke:C.keep e with
    | none=>
      rcases C.none_in_blocks hke with hD|hU
      · have hh:=C.rank_D_lt z w hD
        omega
      · have hh:=C.rank_U_ge z w hU
        omega
    | some j=>
      have hR:=C.rank_keep z w hke
      refine ⟨fun x hx=>C.D_below_keep z w hx hke,fun y hy=>C.keep_below_U z w hke hy,j,by rfl,?_⟩
      change rankCount w j=k-C.D.card
      omega
  · intro i hi
    rcases hi with hD|hU
    · exact C.keep_none_D hD
    · exact C.keep_none_U hU

#print axioms Cut.adversarial_projection_blocks
end SelectionProjection
