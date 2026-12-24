import MaskCoverageFirst
import SparseExtraLocal
namespace SelectionProjection.Certificate
/-- One bit per ordered pair of twin classes replaces an explicit
per-query representative lookup. Every set bit is checked against
the list of actual refuted comparisons. -/
def sparseMaskCoverageFirstCheckL {n : ℕ} (lookup : ClaimLookup) (P : Array ℕ)
    (k b : ℕ) (cuts : Array ExtraCachedCut) (reps : Array (Fin n × Fin n))
    (cls : Fin n → Fin n) (cover : ℕ)
    (choice : ℕ → CachedFirstRule) : Bool :=
  leafNoCheck (decode n P) k &&
  allFin n (fun i => twinsB (decode n P) i (cls i)) &&
  cuts.toList.all (sparseExtraCachedCutCheck lookup n P k (b+1)) &&
  (List.range reps.size).all (fun r =>
    match reps[r]? with
    | none => false
    | some (i,j) => decide (i≠j) && sparseExtraCachedLocalCheckL lookup P k (b+1) i j cuts (choice r)) &&
  decide (coverageMask cls reps.toList = cover) &&
  allFin n (fun i => allFin n (fun j =>
    if i == j || decode n P i j || decode n P j i then true
    else cover.testBit (classCode cls i j)))

theorem sparseMaskCoverageFirstCheckL_sound {n : ℕ} {lookup : ClaimLookup}
    {P : Array ℕ} {k b : ℕ} {cuts : Array ExtraCachedCut}
    {reps : Array (Fin n × Fin n)} {cls : Fin n → Fin n}
    {cover : ℕ} {choice : ℕ → CachedFirstRule}
    (hp : LookupSound lookup)
    (h : sparseMaskCoverageFirstCheckL lookup P k b cuts reps cls cover choice = true) :
    Hard (decode n P) k (b+1) := by
  simp only [sparseMaskCoverageFirstCheckL,Bool.and_eq_true,List.all_eq_true,allFin_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hl,hclass⟩,hcuts⟩,hr⟩,hcover⟩,hm⟩ := h
  have hc : ∀ S ∈ cuts, sparseExtraCachedCutCheck lookup n P k (b+1) S = true := by simpa using hcuts
  apply noSelection_of_forbidden_first (rel (decode n P)) k b (leafNoCheck_sound hl)
  intro i j hne hij hji
  have h0 : decode n P i j = false := by cases hh : decode n P i j <;> simp_all [rel]
  have h1 : decode n P j i = false := by cases hh : decode n P j i <;> simp_all [rel]
  have hh := hm i j
  simp [hne,h0,h1] at hh
  rw [←hcover] at hh
  obtain ⟨⟨u,v⟩,hmem,he⟩ := coverageMask_has (cls:=cls) (i:=i) (j:=j) (xs:=reps.toList) hh
  have hmem' : (u,v) ∈ reps := by simpa using hmem
  obtain ⟨idx,hidx⟩ := Array.mem_iff_getElem?.mp hmem'
  obtain ⟨hhp,hget⟩ := Array.getElem?_eq_some_iff.mp hidx
  have hrep := hr idx (List.mem_range.mpr hhp)
  rw [hidx] at hrep
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hrep
  have hf := sparseExtraCachedLocalCheckL_sound hp hrep.1 hc hrep.2
  rcases he with he|he
  · obtain ⟨ei,ej⟩ := classCode_eq (cls:=cls) (i:=i) (j:=j) he
    have hi : Twins (decode n P) i u := (twinsB_sound (hclass i)).trans
      (ei ▸ (twinsB_sound (hclass u)).symm)
    have hj : Twins (decode n P) j v := (twinsB_sound (hclass j)).trans
      (ej ▸ (twinsB_sound (hclass v)).symm)
    exact twinPair_forbidden hne hrep.1 hi hj hf
  · obtain ⟨ei,ej⟩ := classCode_eq (cls:=cls) (i:=i) (j:=j) he
    have hi : Twins (decode n P) i v := (twinsB_sound (hclass i)).trans
      (ei ▸ (twinsB_sound (hclass v)).symm)
    have hj : Twins (decode n P) j u := (twinsB_sound (hclass j)).trans
      (ej ▸ (twinsB_sound (hclass u)).symm)
    exact twinPair_forbidden hne hrep.1.symm hi hj (cmp_swap_forbidden hrep.1 hf)

#print axioms sparseMaskCoverageFirstCheckL_sound
end SelectionProjection.Certificate
