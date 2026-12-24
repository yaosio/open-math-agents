import RankedConflictMatching
namespace SelectionProjection

/-- Strict conflicting pairs certify guaranteed additional comparison
savings in an extreme-key projection. Every inference is independent
of the number of retained keys and the target rank. -/
theorem Cut.conflict_matching_projection {n m : ℕ} (C : Cut n m)
    (P : Fin n → Fin n → Prop) (Q : Fin m → Fin m → Prop) (t : Tree n)
    (z : Fin n → ℕ) (hz : Function.Injective z) (hzP : ∀ i j, P i j → z i < z j)
    (hIdeal : ∀ i j, P i j → j ∈ C.D → i ∈ C.D)
    (hFilter : ∀ i j, P i j → i ∈ C.U → j ∈ C.U)
    (hQ : ∀ i j, P (C.embed i) (C.embed j) → Q i j)
    (k b : ℕ) (hk : C.D.card≤k) (hk' : k<C.D.card+m)
    (X0 Y0 : Finset (Fin n)) (hX0 : X0⊆C.D) (hY0 : Y0⊆C.U)
    (hX : ∀ x∈X0, ∀ y, P x y → y∈C.U)
    (hY : ∀ x∈Y0, ∀ y, P y x → y∈C.D)
    (M : Finset (Fin n × Fin n))
    (hMem : ∀ p∈M, p.1∈C.D ∧ p.2∈C.U ∧ p.1∉X0 ∧ p.2∉Y0)
    (hInjL : ∀ p∈M, ∀ q∈M, p.1=q.1 → p=q)
    (hInjR : ∀ p∈M, ∀ q∈M, p.2=q.2 → p=q)
    (hConflict : ∀ p∈M, ∀ a b, P p.1 a → a∉C.U → P b p.2 → b∉C.D → P b a)
    (fallback : Fin m) (hT : selectsWithin t P k b) :
    selectsWithin (t.project C.keep fallback (C.fixed z)) Q (k-C.D.card)
      (b-(X0.card+Y0.card+M.card)) := by
  apply C.adaptive_ranked_projection P Q t z hz hzP hIdeal hFilter hQ k b hk hk'
    (X0.card+Y0.card+M.card) _ fallback hT
  intro w hw hW
  let v:=C.extend z w
  have hv:Function.Injective v:=C.extend_injective hz hw
  have hP:∀i j,P i j→v i<v j:=C.extend_respects P Q z w hIdeal hFilter hQ hzP hW
  obtain ⟨hRank,_⟩:=hT v hv hP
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
  let X := rankedLow C.D P v (t.run v)
  let Y := rankedHigh C.U P v (t.run v)
  have hLow : ∀ x∈C.D, v x<v (t.run v) := fun _ hx => C.D_below_keep z w hx hj
  have hHigh : ∀ y∈C.U, v (t.run v)<v y := fun _ hy => C.keep_below_U z w hj hy
  have hcount := ranked_conflict_matching_count C.D C.U X0 Y0 P v (t.run v)
    hP hLow hHigh hX0 hY0 hX hY M hMem hInjL hInjR hConflict
  classical
  refine ⟨X,Y,∅,Finset.filter_subset _ _,Finset.filter_subset _ _,?_,?_,?_,?_⟩
  · simpa [X,Y] using hcount
  · intro x hx y hy
    exact (Finset.mem_filter.mp hx).2 y hy
  · intro x hx y hy
    exact (Finset.mem_filter.mp hx).2 y hy
  · simp

#print axioms Cut.conflict_matching_projection
end SelectionProjection
