import PatternForcing
open Finset
namespace SelectionProjection

/-- Astra's extremal exchange: a required edge from a minimal to a
maximal key is forceable in one comparison, even when the two
outcomes are not isomorphic. -/
theorem minMaxForce {n:ℕ} (P:Fin n→Fin n→Prop) (x y:Fin n)
    (hne:x≠y) (hmin:∀z,¬P z x) (hmax:∀z,¬P y z):
    Forces (leftBranch P x y) P 1 := by
  classical
  have hA : Forces (leftBranch P x y) (leftBranch P x y) 0 :=
    Forces.leaf _ (Equiv.refl _) (fun v hv hp i j hij=>hp i j hij)
  have hB : Forces (leftBranch P x y) (leftBranch P y x) 0 := by
    refine Forces.leaf _ (Equiv.swap x y) ?_
    intro v hv hp i j hij
    have hvyx:=hp y x (Or.inr ⟨rfl,rfl⟩)
    rcases hij with hij|⟨rfl,rfl⟩
    · have hiy : i≠y:=fun h=>hmax j (h ▸ hij)
      have hjx : j≠x:=fun h=>hmin i (h ▸ hij)
      by_cases hix:i=x
      · subst i
        by_cases hjy:j=y
        · subst j
          have hh:=hp x y (Or.inl hij)
          omega
        · rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hjx hjy]
          exact lt_trans hvyx (hp x j (Or.inl hij))
      · by_cases hjy:j=y
        · subst j
          rw [Equiv.swap_apply_of_ne_of_ne hix hiy,Equiv.swap_apply_right]
          exact lt_trans (hp i y (Or.inl hij)) hvyx
        · rw [Equiv.swap_apply_of_ne_of_ne hix hiy,Equiv.swap_apply_of_ne_of_ne hjx hjy]
          exact hp i j (Or.inl hij)
    · rw [Equiv.swap_apply_left,Equiv.swap_apply_right]
      exact hvyx
  exact Forces.cmp P x y hne hA hB

/-- A compositional statement of the forcing cost; allowing arbitrary
semantic embeddings at leaves means no syntactic symmetry is needed. -/
def TransfersBudget {n:ℕ} (P Q:Fin n→Fin n→Prop) (t:ℕ):Prop :=
  ∀ k d (a:Tree n), selectsWithin a Q k d→∃ b:Tree n,selectsWithin b P k (d+t)

theorem Forces.transferBudget {n:ℕ} {P Q:Fin n→Fin n→Prop} {t:ℕ}
    (h:Forces Q P t):TransfersBudget P Q t := by
  intro k d a ha
  exact h.transport a ha

theorem TransfersBudget.comp {n:ℕ} {P Q R:Fin n→Fin n→Prop} {t s:ℕ}
    (h₁:TransfersBudget P Q t) (h₂:TransfersBudget Q R s):
    TransfersBudget P R (s+t) := by
  intro k d a ha
  obtain ⟨b,hb⟩:=h₂ k d a ha
  obtain ⟨c,hc⟩:=h₁ k (d+s) b hb
  exact ⟨c,by simpa [Nat.add_assoc] using hc⟩

/-- Every specified bipartite order is forceable at edge cost,
including graphs with cycles in the underlying undirected graph. -/
theorem bipartite_edge_cost {n:ℕ} (A B:Finset (Fin n)) (hAB:Disjoint A B)
    (E:Finset (Fin n×Fin n))
    (hE:∀ e∈E,e.1∈A∧e.2∈B):
    TransfersBudget (fun _ _=>False) (fun i j=>(i,j)∈E) E.card := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    intro k d t ht
    refine ⟨t,?_⟩
    simpa using ht
  | @insert e E he ih =>
    have hOld:∀w∈E,w.1∈A∧w.2∈B:=fun w hw=>hE w (Finset.mem_insert_of_mem hw)
    have hex:=hE e (Finset.mem_insert_self e E)
    let P : Fin n→Fin n→Prop := fun i j=>(i,j)∈E
    have hn:e.1≠e.2:=by
      intro h
      exact (Finset.disjoint_left.mp hAB) hex.1 (h.symm ▸ hex.2)
    have hmin:∀z,¬P z e.1:=by
      intro z hz
      exact (Finset.disjoint_left.mp hAB) hex.1 (hOld _ hz).2
    have hmax:∀z,¬P e.2 z:=by
      intro z hz
      exact (Finset.disjoint_left.mp hAB) (hOld _ hz).1 hex.2
    have ht := (ih hOld).comp (minMaxForce P e.1 e.2 hn hmin hmax).transferBudget
    have hrel : (fun i j=>(i,j)∈insert e E)=leftBranch P e.1 e.2 := by
      funext i j
      apply propext
      cases e <;> simp [P,leftBranch,or_comm]
    rw [hrel,Finset.card_insert_of_notMem he,Nat.add_comm]
    exact ht

theorem TransfersBudget.lower {n:ℕ} {P Q:Fin n→Fin n→Prop} {t:ℕ}
    (h:TransfersBudget P Q t) (k b:ℕ)
    (hh:¬∃ a:Tree n,selectsWithin a P k (b+t)):
    ¬∃ a:Tree n,selectsWithin a Q k b := by
  rintro ⟨a,ha⟩
  exact hh (h k b a ha)

#print axioms minMaxForce
#print axioms bipartite_edge_cost
end SelectionProjection
