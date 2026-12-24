import ProjectionExtension
namespace SelectionProjection

def Tree.rename {n : ℕ} (f : Equiv.Perm (Fin n)) : Tree n → Tree n
  | .leaf e => .leaf (f e)
  | .cmp i j a b => .cmp (f i) (f j) (a.rename f) (b.rename f)

theorem Tree.rename_run_cost {n : ℕ} (t : Tree n) (f : Equiv.Perm (Fin n))
    (v : Fin n → ℕ) :
    (t.rename f).run v = f (t.run (v ∘ f)) ∧
      ((t.rename f).trace v).length = (t.trace (v ∘ f)).length := by
  induction t with
  | leaf e => simp [Tree.rename,Tree.run,Tree.trace]
  | cmp i j a b ihA ihB =>
    by_cases h : v (f i) < v (f j)
    · simpa [Tree.rename,Tree.run,Tree.trace,Function.comp_def,h] using ihA
    · simpa [Tree.rename,Tree.run,Tree.trace,Function.comp_def,h] using ihB

theorem rankCount_rename {n : ℕ} (f : Equiv.Perm (Fin n)) (v : Fin n→ℕ)
    (e : Fin n) : rankCount v (f e) = rankCount (v ∘ f) e := by
  classical
  let S:=Finset.univ.filter fun i : Fin n => (v ∘ f) i < (v ∘ f) e
  have hS : S.image f = Finset.univ.filter fun i=>v i<v (f e) := by
    ext i
    simp only [S,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨j,hj,rfl⟩;exact hj
    · intro hi
      refine ⟨f.symm i,?_,f.apply_symm_apply i⟩
      simpa using hi
  unfold rankCount
  rw [←hS,Finset.card_image_of_injective _ f.injective]

theorem selectsWithin_rename {n : ℕ} (t : Tree n) (f : Equiv.Perm (Fin n))
    (P Q : Fin n→Fin n→Prop) (k b : ℕ)
    (hf : ∀i j,P i j→Q (f i) (f j))
    (h : selectsWithin t P k b) : selectsWithin (t.rename f) Q k b := by
  intro v hv hQ
  obtain ⟨hr,hb⟩:=h (v ∘ f) (hv.comp f.injective) (fun i j hij=>hQ _ _ (hf i j hij))
  obtain ⟨hRun,hCost⟩:=t.rename_run_cost f v
  change rankCount v ((t.rename f).run v)=k ∧ _
  rw [hRun,rankCount_rename,hCost]
  exact ⟨hr,hb⟩

def leftBranch {n : ℕ} (P : Fin n→Fin n→Prop) (x y : Fin n) (i j : Fin n) : Prop :=
  P i j ∨ (i=x ∧ j=y)

theorem selectsWithin_join {n : ℕ} (P : Fin n→Fin n→Prop) (x y : Fin n)
    (hne : x≠y) (a b : Tree n) (k depth : ℕ)
    (ha : selectsWithin a (leftBranch P x y) k depth)
    (hb : selectsWithin b (leftBranch P y x) k depth) :
    selectsWithin (.cmp x y a b) P k (depth+1) := by
  intro v hv hP
  by_cases h : v x<v y
  · obtain ⟨hr,hc⟩:=ha v hv (by
      intro i j hij
      rcases hij with hP'|⟨rfl,rfl⟩
      · exact hP _ _ hP'
      · exact h)
    simp only [Tree.run,Tree.trace,h,if_true,List.length_cons]
    exact ⟨hr,by omega⟩
  · have h' : v y<v x := by
      have hne' : v x≠v y :=fun hh=>hne (hv hh)
      omega
    obtain ⟨hr,hc⟩:=hb v hv (by
      intro i j hij
      rcases hij with hP'|⟨rfl,rfl⟩
      · exact hP _ _ hP'
      · exact h')
    simp only [Tree.run,Tree.trace,h,if_false,List.length_cons]
    exact ⟨hr,by omega⟩

/-- An outcome-symmetric comparison spends one comparison and can
always reach either child up to relabeling. If a budget b+1 cannot
solve P, its symmetric child cannot be solved at budget b.
The child relations may be stronger than a single added edge as long
as they agree with its transitive consequences on actual inputs. -/
theorem symmetric_opening_lower {n : ℕ} (P A B : Fin n→Fin n→Prop)
    (x y : Fin n) (hne:x≠y) (f:Equiv.Perm (Fin n)) (k b:ℕ)
    (hAB:∀i j,A i j→B (f i) (f j))
    (hA:∀v:Fin n→ℕ,(∀i j,P i j→v i<v j)→v x<v y→∀i j,A i j→v i<v j)
    (hB:∀v:Fin n→ℕ,(∀i j,P i j→v i<v j)→v y<v x→∀i j,B i j→v i<v j)
    (hHard:¬∃t:Tree n,selectsWithin t P k (b+1)) :
    ¬∃t:Tree n,selectsWithin t A k b := by
  rintro ⟨t,ht⟩
  have htB:=selectsWithin_rename t f A B k b hAB ht
  apply hHard
  refine ⟨.cmp x y t (t.rename f),?_⟩
  apply selectsWithin_join P x y hne t (t.rename f) k b
  · intro v hv hP
    apply ht v hv
    apply hA v (fun i j hij=>hP i j (Or.inl hij)) (hP x y (Or.inr ⟨rfl,rfl⟩))
  · intro v hv hP
    apply htB v hv
    apply hB v (fun i j hij=>hP i j (Or.inl hij)) (hP y x (Or.inr ⟨rfl,rfl⟩))

#print axioms Tree.rename_run_cost
#print axioms rankCount_rename
#print axioms selectsWithin_rename
#print axioms symmetric_opening_lower
end SelectionProjection
