import SymmetricOpening
namespace SelectionProjection

/-- A pattern-forcing comparison prefix. Unlike a symmetric opening,
its two branches can reach entirely different partial orders. Each
leaf only needs to entail a relabeled copy of the target pattern. -/
inductive Forces {n:ℕ} (Q:Fin n→Fin n→Prop) : (Fin n→Fin n→Prop)→ℕ→Prop
  | leaf (P:Fin n→Fin n→Prop) (f:Equiv.Perm (Fin n))
      (h:∀v:Fin n→ℕ, Function.Injective v→(∀i j,P i j→v i<v j)→
        ∀i j,Q i j→v (f i)<v (f j)) : Forces Q P 0
  | cmp (P:Fin n→Fin n→Prop) (x y:Fin n) (hne:x≠y) {a b:ℕ}
      (hA:Forces Q (leftBranch P x y) a)
      (hB:Forces Q (leftBranch P y x) b) : Forces Q P (max a b+1)

theorem budget_mono_for_forcing {n:ℕ} {P:Fin n→Fin n→Prop} {t:Tree n}
    {k d e:ℕ} (h:selectsWithin t P k d) (hde:d≤e) : selectsWithin t P k e := by
  intro v hv hp
  obtain ⟨hr,hb⟩:=h v hv hp
  exact ⟨hr,hb.trans hde⟩

/-- Any solving strategy for the forced pattern can be grafted onto
every leaf of the opening, with the appropriate leaf-local relabeling. -/
theorem Forces.transport {n:ℕ} {Q P:Fin n→Fin n→Prop} {height:ℕ}
    (h:Forces Q P height) {k d:ℕ} (t:Tree n)
    (hT:selectsWithin t Q k d) :
    ∃ u:Tree n, selectsWithin u P k (d+height) := by
  induction h with
  | leaf P f hf =>
    refine ⟨t.rename f,?_⟩
    intro v hv hp
    obtain ⟨hr,hb⟩:=hT (v∘f) (hv.comp f.injective)
      (fun i j hij=>hf v hv hp i j hij)
    obtain ⟨hRun,hCost⟩:=t.rename_run_cost f v
    change rankCount v ((t.rename f).run v)=k ∧ _
    rw [hRun,rankCount_rename,hCost]
    exact ⟨hr,by omega⟩
  | @cmp P x y hne a b hA hB ihA ihB =>
    obtain ⟨u,hu⟩:=ihA
    obtain ⟨v,hv⟩:=ihB
    have hu':selectsWithin u (leftBranch P x y) k (d+max a b):=
      budget_mono_for_forcing hu (by omega)
    have hv':selectsWithin v (leftBranch P y x) k (d+max a b):=
      budget_mono_for_forcing hv (by omega)
    refine ⟨.cmp x y u v,?_⟩
    simpa [Nat.add_assoc] using selectsWithin_join P x y hne u v k (d+max a b) hu' hv'

theorem Forces.lower {n:ℕ} {Q P:Fin n→Fin n→Prop} {height:ℕ}
    (h:Forces Q P height) (k d:ℕ)
    (hHard:¬∃t:Tree n,selectsWithin t P k (d+height)) :
    ¬∃t:Tree n,selectsWithin t Q k d := by
  rintro ⟨t,ht⟩
  exact hHard (h.transport t ht)

#print axioms Forces.lower
end SelectionProjection
