import ProjectionExtension
namespace SelectionProjection

/-- At a certified selection state, each still-locked maximal key
having only its original partner as an immediate predecessor takes
two slots at or above the answer: itself and that partner. Distinct
disjoint pairs cannot be packed beyond the available rank capacity.
This is an obstruction to a strategy that leaves too many maxima
locked through the endgame; it does not assert the adversary can
maintain the locks. -/
theorem locked_pair_capacity {n:ℕ} (P:Fin n→Fin n→Prop)
    (v:Fin n→ℕ) (e:Fin n) (X:Finset (Fin n)) (partner:Fin n→Fin n)
    (hP:∀i j,P i j→v i<v j)
    (hEComp:∀j,j≠e→P j e∨P e j)
    (hNotMax:∃j,v e<v j)
    (hMax:∀x∈X,∀j,¬P x j)
    (hUnique:∀x∈X,∀j,P j x→j=partner x∨P j (partner x))
    (hInj:Set.InjOn partner (↑X:Set (Fin n)))
    (hDis:Disjoint X (X.image partner)):
    2*X.card≤n-rankCount v e:=by
  classical
  have heX:∀x∈X,x≠e:=by
    intro x hx h
    subst x
    obtain ⟨j,hj⟩:=hNotMax
    have hn:j≠e:=by intro hh;subst j;omega
    rcases hEComp j hn with h|h
    · have hh:=hP _ _ h;omega
    · exact hMax e hx j h
  have hAbove:∀x∈X,P e x:=by
    intro x hx
    rcases hEComp x (heX x hx) with h|h
    · exact False.elim (hMax x hx e h)
    · exact h
  let S:Finset (Fin n):=(Finset.univ.filter fun j=>v j<v e)ᶜ
  have hSub:X∪X.image partner⊆S:=by
    intro j hj
    rw [Finset.mem_union] at hj
    unfold S
    simp only [Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases hj with hj|hj
    · have h:=hP _ _ (hAbove j hj);omega
    · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hj
      rcases hUnique x hx e (hAbove x hx) with h|h
      · rw [←h];omega
      · have hh:=hP _ _ h;omega
  have hcard:=Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDis,Finset.card_image_of_injOn hInj] at hcard
  have hS:S.card=n-rankCount v e:=by
    unfold S rankCount
    rw [Finset.card_compl,Fintype.card_fin]
  rw [hS] at hcard
  omega

#print axioms locked_pair_capacity
end SelectionProjection

namespace SelectionProjection

/-- All keys in the known upward cones of the partners of locked
maximal leaves must fit on the at-or-above side of the answer. This
strictly strengthens counting only the original disjoint pairs. -/
noncomputable def lockedCone {n:ℕ} (P:Fin n→Fin n→Prop)
    (X:Finset (Fin n)) (partner:Fin n→Fin n):Finset (Fin n):=by
  classical
  exact Finset.univ.filter fun j=>∃x∈X,j=partner x∨P (partner x) j

theorem locked_upward_capacity {n:ℕ} (P:Fin n→Fin n→Prop)
    (v:Fin n→ℕ) (e:Fin n) (X:Finset (Fin n)) (partner:Fin n→Fin n)
    (hP:∀i j,P i j→v i<v j)
    (hEComp:∀j,j≠e→P j e∨P e j)
    (hNotMax:∃j,v e<v j)
    (hMax:∀x∈X,∀j,¬P x j)
    (hUnique:∀x∈X,∀j,P j x→j=partner x∨P j (partner x)):
    (lockedCone P X partner).card≤n-rankCount v e:=by
  classical
  have heX:∀x∈X,x≠e:=by
    intro x hx h
    subst x
    obtain ⟨j,hj⟩:=hNotMax
    have hn:j≠e:=by intro hh;subst j;omega
    rcases hEComp j hn with h|h
    · have hh:=hP _ _ h;omega
    · exact hMax e hx j h
  have hPartner:∀x∈X,v e≤v (partner x):=by
    intro x hx
    have hEdge:P e x:=by
      rcases hEComp x (heX x hx) with h|h
      · exact False.elim (hMax x hx e h)
      · exact h
    rcases hUnique x hx e hEdge with h|h
    · rw [←h]
    · exact le_of_lt (hP _ _ h)
  let S:Finset (Fin n):=(Finset.univ.filter fun j=>v j<v e)ᶜ
  have hSub:lockedCone P X partner⊆S:=by
    intro j hj
    unfold lockedCone at hj
    obtain ⟨x,hx,hj⟩:=(Finset.mem_filter.mp hj).2
    have h:=hPartner x hx
    unfold S
    simp only [Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases hj with rfl|hPj
    · omega
    · have hh:=hP _ _ hPj;omega
  have hc:=Finset.card_le_card hSub
  unfold S rankCount at *
  rwa [Finset.card_compl,Fintype.card_fin] at hc

#print axioms locked_upward_capacity
end SelectionProjection
