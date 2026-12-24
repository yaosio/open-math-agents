import LockedPair
import Mathlib.Logic.Relation
namespace SelectionProjection

/-- A later comparison graph which avoids x cannot change the final
incoming gateway of a path to x: its last step comes from an initial
edge, which already factors through an initial predecessor gateway. -/
theorem locked_incoming_factor {α:Type} (A B:α→α→Prop)
    (x:α) (N:Finset α)
    (hAvoid:∀y,¬B y x)
    (hInitial:∀y,A y x→∃p∈N,y=p∨Relation.TransGen A y p):
    ∀y,Relation.TransGen (fun i j=>A i j∨B i j) y x→
      ∃p∈N,y=p∨Relation.TransGen (fun i j=>A i j∨B i j) y p := by
  intro y h
  cases h with
  | single hy =>
    rcases hy with hy|hy
    · obtain ⟨p,hp,h⟩:=hInitial y hy
      refine ⟨p,hp,?_⟩
      rcases h with rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Relation.TransGen.mono (r:=A) (p:=fun i j=>A i j∨B i j) (fun _ _ h=>Or.inl h) _ _ h)
    · exact False.elim (hAvoid _ hy)
  | tail hPath hLast =>
    rcases hLast with hLast|hLast
    · obtain ⟨p,hp,h⟩:=hInitial _ hLast
      refine ⟨p,hp,Or.inr ?_⟩
      rcases h with rfl|h
      · exact hPath
      · exact hPath.trans (Relation.TransGen.mono (r:=A) (p:=fun i j=>A i j∨B i j) (fun _ _ h=>Or.inl h) _ _ h)
    · exact False.elim (hAvoid _ hLast)

theorem locked_maximal {α:Type} (A B:α→α→Prop) (x:α)
    (hA:∀y,¬A x y) (hB:∀y,¬B x y):
    ∀y,¬Relation.TransGen (fun i j=>A i j∨B i j) x y := by
  intro y h
  induction h with
  | single h =>
    rcases h with h|h
    · exact hA _ h
    · exact hB _ h
  | tail h1 h2 ih=>exact ih

/-- All terminal keys at/above the selected rank form an initial-order
upset of exactly n-k elements (k zero-based), containing each locked
maximal key and at least one of its old incoming gateways. This yields
a finite combinatorial capacity test for locked maxima, including
multiple possible predecessors and shared gateways. -/
theorem locked_upset_capacity {n:ℕ} (P F:Fin n→Fin n→Prop)
    (v:Fin n→ℕ) (e:Fin n) (X:Finset (Fin n)) (N:Fin n→Finset (Fin n))
    (hExt:∀i j,P i j→F i j) (hF:∀i j,F i j→v i<v j)
    (hEComp:∀j,j≠e→F j e∨F e j)
    (hNotMax:∃j,v e<v j)
    (hMax:∀x∈X,∀j,¬F x j)
    (hIncoming:∀x∈X,∀j,F j x→∃p∈N x,j=p∨F j p):
    ∃S:Finset (Fin n),S.card=n-rankCount v e∧X⊆S∧
      (∀x∈X,∃p∈N x,p∈S)∧(∀i∈S,∀j,P i j→j∈S):=by
  classical
  let S:Finset (Fin n):=(Finset.univ.filter fun j=>v j<v e)ᶜ
  have hS:∀j,j∈S↔v e≤v j:=by intro j;unfold S;simp
  have hEdge:∀x∈X,F e x:=by
    intro x hx
    have hxne:x≠e:=by
      intro h;subst x
      obtain ⟨j,hj⟩:=hNotMax
      have hn:j≠e:=by intro hh;subst j;omega
      rcases hEComp j hn with h|h
      · have hh:=hF _ _ h;omega
      · exact hMax e hx j h
    rcases hEComp x hxne with h|h
    · exact False.elim (hMax x hx e h)
    · exact h
  refine ⟨S,?_,?_,?_,?_⟩
  · unfold S rankCount
    rw [Finset.card_compl,Fintype.card_fin]
  · intro x hx
    exact (hS x).mpr (le_of_lt (hF _ _ (hEdge x hx)))
  · intro x hx
    obtain ⟨p,hp,h⟩:=hIncoming x hx e (hEdge x hx)
    refine ⟨p,hp,(hS p).mpr ?_⟩
    rcases h with rfl|h
    · exact le_rfl
    · exact le_of_lt (hF _ _ h)
  · intro i hi j hij
    exact (hS j).mpr ((hS i).mp hi |>.trans (le_of_lt (hF _ _ (hExt _ _ hij))))

#print axioms locked_incoming_factor
#print axioms locked_maximal
#print axioms locked_upset_capacity
end SelectionProjection
