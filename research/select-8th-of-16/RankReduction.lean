import SymmetricOpening
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
namespace SelectionProjection

/-- Rank of a distinct input is strictly monotone with its value. -/
theorem rankCount_lt_of_value_lt {n : ℕ} {v : Fin n → ℕ} {e f : Fin n}
    (hef : v e < v f) : rankCount v e < rankCount v f := by
  classical
  unfold rankCount
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_trans hi hef
  · intro h
    have hh : e ∈ Finset.univ.filter (fun i : Fin n => v i < v f) := by simp [hef]
    rw [←h] at hh
    simpa using hh

theorem rankCount_lt_card {n : ℕ} (v : Fin n → ℕ) (e : Fin n) :
    rankCount v e < n := by
  classical
  unfold rankCount
  have h : Finset.univ.filter (fun i : Fin n => v i < v e) ⊂ Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨Finset.filter_subset _ _, fun h => by
      have he : e ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [←h] at he
      simpa using he⟩
  simpa using Finset.card_lt_card h

theorem rankCount_injective {n : ℕ} {v : Fin n → ℕ} (hv : Function.Injective v) :
    Function.Injective (rankCount v) := by
  intro e f h
  apply hv
  rcases lt_trichotomy (v e) (v f) with hlt|heq|hgt
  · exact False.elim ((ne_of_lt (rankCount_lt_of_value_lt hlt)) h)
  · exact heq
  · exact False.elim ((ne_of_lt (rankCount_lt_of_value_lt hgt)) h.symm)

theorem rankCount_exists {n : ℕ} {v : Fin n → ℕ} (hv : Function.Injective v)
    (k : ℕ) (hk : k < n) : ∃ e, rankCount v e = k := by
  let f : Fin n → Fin n := fun e => ⟨rankCount v e, rankCount_lt_card v e⟩
  have hf : Function.Injective f := fun _ _ he => rankCount_injective hv (congrArg Fin.val he)
  have hs : Function.Surjective f := by
    by_contra h
    exact (Nat.lt_irrefl _) (Fintype.card_lt_of_injective_not_surjective f hf h)
  obtain ⟨e,he⟩ := hs ⟨k,hk⟩
  exact ⟨e,congrArg Fin.val he⟩

/-- Removing provably too-small and too-large keys cannot discard the
answer; the retained answer rank shifts by the number removed below. -/
theorem Cut.retained_rank_of_full {n m : ℕ} (C : Cut n m)
    (v : Fin n → ℕ) (hv : Function.Injective v) (k : ℕ)
    (hD : ∀ i ∈ C.D, rankCount v i < k)
    (hU : ∀ i ∈ C.U, k < rankCount v i)
    (e : Fin n) (he : rankCount v e = k) :
    ∃ j : Fin m, C.embed j = e ∧
      rankCount (v ∘ C.embed) j + C.D.card = k := by
  classical
  have eD : e ∉ C.D := fun h => (Nat.ne_of_lt (hD e h)) he
  have eU : e ∉ C.U := fun h => (Nat.ne_of_lt (hU e h)) he.symm
  have hne := (C.retained e).mpr ⟨eD,eU⟩
  cases hke : C.keep e with
  | none => exact False.elim (hne hke)
  | some j =>
    refine ⟨j,C.back e j hke,?_⟩
    have belowD : ∀ i ∈ C.D, v i < v e := by
      intro i hi
      by_contra! h
      rcases lt_or_eq_of_le h with hh|hh
      · have := rankCount_lt_of_value_lt hh
        have := hD i hi
        omega
      · have := hv hh
        subst i
        exact eD hi
    have aboveU : ∀ i ∈ C.U, v e < v i := by
      intro i hi
      by_contra! h
      rcases lt_or_eq_of_le h with hh|hh
      · have := rankCount_lt_of_value_lt hh
        have := hU i hi
        omega
      · have := hv hh
        subst i
        exact eU hi
    let S : Finset (Fin m) := Finset.univ.filter (fun x => v (C.embed x) < v e)
    have hS : S.image C.embed ∪ C.D = Finset.univ.filter (fun i => v i < v e) := by
      ext i
      simp only [Finset.mem_union,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,S]
      constructor
      · rintro (⟨x,hx,rfl⟩|hi)
        · exact hx
        · exact belowD i hi
      · intro hi
        by_cases hiD : i ∈ C.D
        · exact Or.inr hiD
        · have hiU : i ∉ C.U := fun h => (not_lt_of_ge (Nat.le_of_lt (aboveU i h))) hi
          have hne := (C.retained i).mpr ⟨hiD,hiU⟩
          cases hki : C.keep i with
          | none => exact False.elim (hne hki)
          | some x =>
            left
            refine ⟨x,?_,C.back i x hki⟩
            rwa [C.back i x hki]
    have hDisj : Disjoint (S.image C.embed) C.D := by
      refine Finset.disjoint_left.mpr ?_
      intro i hi hD
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
      exact ((C.some_outside (C.ret x)).1) hD
    have hcard := congrArg Finset.card hS
    rw [Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injective _ C.embed_injective] at hcard
    have hj : C.embed j = e := C.back e j hke
    unfold rankCount at he ⊢
    change (Finset.univ.filter (fun x : Fin m => v (C.embed x) < v (C.embed j))).card + C.D.card = k
    rw [hj]
    exact hcard.trans he


def Tree.embedKeys {m n : ℕ} (f : Fin m → Fin n) : Tree m → Tree n
  | .leaf x => .leaf (f x)
  | .cmp x y a b => .cmp (f x) (f y) (a.embedKeys f) (b.embedKeys f)

theorem Tree.embedKeys_run_cost {m n : ℕ} (t : Tree m) (f : Fin m → Fin n)
    (v : Fin n → ℕ) :
    (t.embedKeys f).run v = f (t.run (v ∘ f)) ∧
    ((t.embedKeys f).trace v).length = (t.trace (v ∘ f)).length := by
  induction t with
  | leaf x => simp [Tree.embedKeys,Tree.run,Tree.trace]
  | cmp x y a b ihA ihB =>
    by_cases h : v (f x) < v (f y)
    · simpa [Tree.embedKeys,Tree.run,Tree.trace,Function.comp_def,h] using ihA
    · simpa [Tree.embedKeys,Tree.run,Tree.trace,Function.comp_def,h] using ihB

/-- Exact upper transfer: ignore keys already known to be strictly
below or strictly above the desired full rank. -/
theorem Cut.lift_selection {n m : ℕ} (C : Cut n m)
    (P : Fin n → Fin n → Prop) (k b : ℕ) (hk : k < n)
    (hD : ∀ v : Fin n → ℕ, Function.Injective v →
      (∀ i j, P i j → v i < v j) → ∀ i ∈ C.D, rankCount v i < k)
    (hU : ∀ v : Fin n → ℕ, Function.Injective v →
      (∀ i j, P i j → v i < v j) → ∀ i ∈ C.U, k < rankCount v i)
    (t : Tree m)
    (ht : selectsWithin t (fun i j => P (C.embed i) (C.embed j)) (k-C.D.card) b) :
    selectsWithin (t.embedKeys C.embed) P k b := by
  intro v hv hP
  obtain ⟨e,he⟩ := rankCount_exists hv k hk
  obtain ⟨j,hj,hrj⟩ := C.retained_rank_of_full v hv k (hD v hv hP) (hU v hv hP) e he
  have hw := hv.comp C.embed_injective
  obtain ⟨hr,hb⟩ := ht (v ∘ C.embed) hw (fun i j hij => hP _ _ hij)
  change rankCount (v ∘ C.embed) (t.run (v ∘ C.embed)) = k-C.D.card at hr
  have heq : t.run (v ∘ C.embed) = j := rankCount_injective hw (by omega)
  obtain ⟨hRun,hCost⟩ := t.embedKeys_run_cost C.embed v
  change rankCount v ((t.embedKeys C.embed).run v) = k ∧ _
  rw [hRun,heq,hj,hCost]
  exact ⟨he,hb⟩

/-- Lower-known predecessors give a direct lower bound on rank. -/
theorem known_pred_card_le_rank {n : ℕ} {P : Fin n → Fin n → Prop}
    [DecidableRel P] (v : Fin n → ℕ)
    (hP : ∀ i j,P i j → v i < v j) (e : Fin n) :
    (Finset.univ.filter (fun i => P i e)).card ≤ rankCount v e := by
  unfold rankCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact hP i e hi

/-- Known successors bound the rank from above, exactly as in the
bitmask reduction used by the checker. -/
theorem rank_add_known_succ_lt_card {n : ℕ} {P : Fin n → Fin n → Prop}
    [DecidableRel P] (v : Fin n → ℕ)
    (hP : ∀ i j,P i j → v i < v j) (e : Fin n) :
    rankCount v e + (Finset.univ.filter (P e)).card < n := by
  classical
  let L := Finset.univ.filter (fun i : Fin n => v i < v e)
  let R := Finset.univ.filter (P e)
  have hDisj : Disjoint L R := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    have h1 : v i < v e := (Finset.mem_filter.mp hi).2
    have h2 : P e i := (Finset.mem_filter.mp hj).2
    exact (not_lt_of_ge (Nat.le_of_lt (hP e i h2))) h1
  have hnot : e ∉ L ∪ R := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact (lt_irrefl (v e)) (Finset.mem_filter.mp h).2
    · exact (lt_irrefl (v e)) (hP e e (Finset.mem_filter.mp h).2)
  have hsub : L ∪ R ⊂ (Finset.univ : Finset (Fin n)) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨Finset.subset_univ _, fun h => hnot (h ▸ Finset.mem_univ e)⟩
  have hh := Finset.card_lt_card hsub
  rw [Finset.card_union_of_disjoint hDisj] at hh
  simpa [rankCount,L,R] using hh


/-- Exact rank-reduction equivalence for arbitrary comparison selection.
Unlike a one-sided bound, this justifies both lower and upper oracle
contracts on the smaller problem. -/
theorem Cut.rank_reduction_iff {n m : ℕ} (C : Cut n m)
    (P : Fin n → Fin n → Prop) (k b : ℕ)
    (z : Fin n → ℕ) (hz : Function.Injective z) (hzP : ∀ i j, P i j → z i < z j)
    (hIdeal : ∀ i j, P i j → j ∈ C.D → i ∈ C.D)
    (hFilter : ∀ i j, P i j → i ∈ C.U → j ∈ C.U)
    (hk : C.D.card ≤ k) (hk' : k < C.D.card + m)
    (hD : ∀ v : Fin n → ℕ, Function.Injective v →
      (∀ i j, P i j → v i < v j) → ∀ i ∈ C.D, rankCount v i < k)
    (hU : ∀ v : Fin n → ℕ, Function.Injective v →
      (∀ i j, P i j → v i < v j) → ∀ i ∈ C.U, k < rankCount v i) :
    (∃ t : Tree n, selectsWithin t P k b) ↔
    (∃ t : Tree m, selectsWithin t (fun i j => P (C.embed i) (C.embed j)) (k-C.D.card) b) := by
  constructor
  · rintro ⟨t,ht⟩
    let f : Fin m := ⟨0,by omega⟩
    refine ⟨t.project C.keep f (C.fixed z),?_⟩
    simpa using C.adversarial_projection P (fun i j => P (C.embed i) (C.embed j))
      t z hz hzP hIdeal hFilter (fun _ _ h=>h) k b hk hk'
      ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _)
      (by simp) (by simp) f ht
  · rintro ⟨t,ht⟩
    have hkn : k < n := by have := C.card; omega
    exact ⟨t.embedKeys C.embed,C.lift_selection P k b hkn hD hU t ht⟩

#print axioms rankCount_exists
#print axioms Cut.retained_rank_of_full
#print axioms Cut.lift_selection
#print axioms Cut.rank_reduction_iff
#print axioms known_pred_card_le_rank
#print axioms rank_add_known_succ_lt_card
end SelectionProjection
