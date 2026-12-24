import CachedNatClassFirst
namespace SelectionProjection.Certificate

/-- Reversing a comparison and swapping its two subtrees preserves
the selection behaviour and comparison count on distinct inputs. -/
theorem cmp_swap_selectsWithin {n : ℕ} {P : Fin n → Fin n → Prop}
    {i j : Fin n} {a t : Tree n} {k b : ℕ} (hne : i≠j)
    (h : selectsWithin (.cmp i j a t) P k b) :
    selectsWithin (.cmp j i t a) P k b := by
  intro v hv hP
  have hh := h v hv hP
  by_cases hij : v i < v j
  · have hji : ¬ v j < v i := by omega
    simpa [Tree.run,Tree.trace,hij,hji] using hh
  · have hji : v j < v i := by
      have hh := hv.ne hne
      omega
    simpa [Tree.run,Tree.trace,hij,hji] using hh

theorem cmp_swap_forbidden {n : ℕ} {P : Fin n → Fin n → Prop}
    {i j : Fin n} {k b : ℕ} (hne : i≠j)
    (h : ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) P k b) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp j i a t) P k b := by
  intro a t ht
  exact h t a (cmp_swap_selectsWithin hne.symm ht)

def unorderedClassFirstCheckL {n : ℕ} (lookup : ClaimLookup) (P : Array ℕ)
    (k b : ℕ) (cuts : Array CachedNatCut) (reps : Array (Fin n × Fin n))
    (cls : Fin n → Fin n) (pick : Fin n → Fin n → ℕ)
    (choice : ℕ → CachedFirstRule) : Bool :=
  leafNoCheck (decode n P) k &&
  allFin n (fun i => twinsB (decode n P) i (cls i)) &&
  cuts.toList.all (cachedNatCutCheck n P k (b+1)) &&
  (List.range reps.size).all (fun r =>
    match reps[r]? with
    | none => false
    | some (i,j) => decide (i≠j) && cachedNatLocalCheckL lookup P k (b+1) i j cuts (choice r)) &&
  allFin n (fun i => allFin n (fun j =>
    if i == j || decode n P i j || decode n P j i then true else
      let code := pick i j
      match reps[code/2]? with
      | none => false
      | some (u,v) =>
        if code.testBit 0 then (cls i == cls v) && (cls j == cls u)
        else (cls i == cls u) && (cls j == cls v)))

theorem unorderedClassFirstCheckL_sound {n : ℕ} {lookup : ClaimLookup}
    {P : Array ℕ} {k b : ℕ} {cuts : Array CachedNatCut}
    {reps : Array (Fin n × Fin n)} {cls : Fin n → Fin n}
    {pick : Fin n → Fin n → ℕ} {choice : ℕ → CachedFirstRule}
    (hp : LookupSound lookup)
    (h : unorderedClassFirstCheckL lookup P k b cuts reps cls pick choice = true) :
    Hard (decode n P) k (b+1) := by
  simp only [unorderedClassFirstCheckL,Bool.and_eq_true,List.all_eq_true,allFin_iff] at h
  obtain ⟨⟨⟨⟨hl,hclass⟩,hcuts⟩,hr⟩,hm⟩ := h
  have hc : ∀ S ∈ cuts, cachedNatCutCheck n P k (b+1) S = true := by simpa using hcuts
  apply noSelection_of_forbidden_first (rel (decode n P)) k b (leafNoCheck_sound hl)
  intro i j hne hij hji
  have h0 : decode n P i j = false := by cases hh : decode n P i j <;> simp_all [rel]
  have h1 : decode n P j i = false := by cases hh : decode n P j i <;> simp_all [rel]
  have hh := hm i j
  simp [hne,h0,h1] at hh
  cases he : reps[(pick i j)/2]? with
  | none => simp [he] at hh
  | some pair =>
    rcases pair with ⟨u,v⟩
    rw [he] at hh
    obtain ⟨hhp,hget⟩ := Array.getElem?_eq_some_iff.mp he
    have hrep := hr ((pick i j)/2) (List.mem_range.mpr hhp)
    rw [he] at hrep
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hrep
    have hf := cachedNatLocalCheckL_sound hp hrep.1 hc hrep.2
    by_cases flip : pick i j % 2 = 1
    · simp [flip] at hh
      have hi : Twins (decode n P) i v := (twinsB_sound (hclass i)).trans
        (hh.1 ▸ (twinsB_sound (hclass v)).symm)
      have hj : Twins (decode n P) j u := (twinsB_sound (hclass j)).trans
        (hh.2 ▸ (twinsB_sound (hclass u)).symm)
      exact twinPair_forbidden hne hrep.1.symm hi hj (cmp_swap_forbidden hrep.1 hf)
    · simp [flip] at hh
      have hi : Twins (decode n P) i u := (twinsB_sound (hclass i)).trans
        (hh.1 ▸ (twinsB_sound (hclass u)).symm)
      have hj : Twins (decode n P) j v := (twinsB_sound (hclass j)).trans
        (hh.2 ▸ (twinsB_sound (hclass v)).symm)
      exact twinPair_forbidden hne hrep.1 hi hj hf

#print axioms unorderedClassFirstCheckL_sound
end SelectionProjection.Certificate
