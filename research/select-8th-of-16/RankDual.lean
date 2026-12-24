import RankReduction
namespace SelectionProjection

def reverseInput {n : ℕ} (v : Fin n → ℕ) (x : Fin n) : ℕ :=
  maxVal v - v x

theorem reverseInput_lt {n : ℕ} (v : Fin n → ℕ) (x y : Fin n) :
    reverseInput v x < reverseInput v y ↔ v y < v x := by
  unfold reverseInput
  have hx := le_maxVal v x
  have hy := le_maxVal v y
  omega

theorem reverseInput_injective {n : ℕ} {v : Fin n → ℕ} (hv : Function.Injective v) :
    Function.Injective (reverseInput v) := by
  intro x y h
  apply hv
  unfold reverseInput at h
  have hx := le_maxVal v x
  have hy := le_maxVal v y
  omega

theorem rankCount_reverse_add {n : ℕ} {v : Fin n → ℕ}
    (hv : Function.Injective v) (e : Fin n) :
    rankCount v e + rankCount (reverseInput v) e = n-1 := by
  classical
  let L := Finset.univ.filter (fun i : Fin n => v i < v e)
  let R := Finset.univ.filter (fun i : Fin n => reverseInput v i < reverseInput v e)
  have hDisj : Disjoint L R := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (reverseInput_lt v i e).mp (Finset.mem_filter.mp hj).2
    omega
  have hUnion : L ∪ R = (Finset.univ : Finset (Fin n)).erase e := by
    ext i
    simp only [L,R,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_erase,reverseInput_lt,and_true]
    constructor
    · intro h he
      subst i
      omega
    · intro he
      have hne : v i ≠ v e := fun hh => he (hv hh)
      omega
  have h := congrArg Finset.card hUnion
  rw [Finset.card_union_of_disjoint hDisj, Finset.card_erase_of_mem (Finset.mem_univ e)] at h
  simpa [rankCount,L,R] using h

def Tree.reverseQueries {n : ℕ} : Tree n → Tree n
  | .leaf e => .leaf e
  | .cmp x y a b => .cmp y x a.reverseQueries b.reverseQueries

theorem Tree.reverseQueries_run_cost {n : ℕ} (t : Tree n) (v : Fin n → ℕ) :
    t.reverseQueries.run v = t.run (reverseInput v) ∧
      (t.reverseQueries.trace v).length = (t.trace (reverseInput v)).length := by
  induction t with
  | leaf e => simp [Tree.reverseQueries,Tree.run,Tree.trace]
  | cmp x y a b ihA ihB =>
    by_cases h : v y < v x
    · simp only [Tree.reverseQueries,Tree.run,Tree.trace,reverseInput_lt,h,if_true,List.length_cons]
      exact ⟨ihA.1,congrArg (fun n => n+1) ihA.2⟩
    · simp only [Tree.reverseQueries,Tree.run,Tree.trace,reverseInput_lt,h,if_false,List.length_cons]
      exact ⟨ihB.1,congrArg (fun n => n+1) ihB.2⟩

theorem selectsWithin_reverse {n : ℕ} {P : Fin n → Fin n → Prop} {k b : ℕ}
    {t : Tree n} (ht : selectsWithin t P k b) :
    selectsWithin t.reverseQueries (fun i j=>P j i) (n-1-k) b := by
  intro v hv hP
  have hW : ∀ i j,P i j → reverseInput v i < reverseInput v j :=
    fun i j hij => (reverseInput_lt v i j).mpr (hP j i hij)
  obtain ⟨hr,hb⟩ := ht (reverseInput v) (reverseInput_injective hv) hW
  change rankCount (reverseInput v) (t.run (reverseInput v)) = k at hr
  obtain ⟨hRun,hCost⟩ := t.reverseQueries_run_cost v
  change rankCount v (t.reverseQueries.run v) = n-1-k ∧ _
  rw [hRun,hCost]
  have hsum := rankCount_reverse_add hv (t.run (reverseInput v))
  exact ⟨by omega,hb⟩

/-- Arbitrary finite rank selection is exactly preserved by order reversal. -/
theorem rank_dual_iff {n : ℕ} (P : Fin n → Fin n → Prop) (k b : ℕ) (hk : k < n) :
    (∃ t : Tree n,selectsWithin t P k b) ↔
    (∃ t : Tree n,selectsWithin t (fun i j=>P j i) (n-1-k) b) := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t.reverseQueries,selectsWithin_reverse ht⟩
  · rintro ⟨t,ht⟩
    refine ⟨t.reverseQueries,?_⟩
    have h := selectsWithin_reverse ht
    have he : n-1-(n-1-k)=k := by omega
    simpa only [he] using h

#print axioms rankCount_reverse_add
#print axioms selectsWithin_reverse
#print axioms rank_dual_iff
end SelectionProjection
