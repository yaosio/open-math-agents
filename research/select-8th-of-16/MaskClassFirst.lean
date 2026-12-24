import MaskLocal
import ClassFirst
namespace SelectionProjection.Certificate
def maskClassFirstCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n)
    (k b : ℕ) (cuts : Array CutSpec) (reps : Array (Fin n × Fin n))
    (cls : Fin n → Fin n) (pick : Fin n → Fin n → ℕ) (choice : ℕ → CachedFirstRule) : Bool :=
  leafNoCheck P k &&
  allFin n (fun i => twinsB P i (cls i)) &&
  cuts.toList.all (linearCutSpecCheck P k (b+1)) &&
  (List.range reps.size).all (fun r =>
    match reps[r]? with
    | none => false
    | some (i,j) => decide (i ≠ j) && maskLocalCheck prior P k (b+1) i j cuts (choice r)) &&
  allFin n (fun i => allFin n (fun j =>
    if i == j || P i j || P j i then true else
      match reps[pick i j]? with
      | none => false
      | some (u,v) => (cls i == cls u) && (cls j == cls v)))

theorem maskClassFirstCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {cuts : Array CutSpec} {reps : Array (Fin n × Fin n)}
    {cls : Fin n → Fin n} {pick : Fin n → Fin n → ℕ} {choice : ℕ → CachedFirstRule}
    (hp : ∀ q ∈ prior, q.Sound)
    (h : maskClassFirstCheck prior P k b cuts reps cls pick choice = true) : Hard P k (b+1) := by
  simp only [maskClassFirstCheck,Bool.and_eq_true,List.all_eq_true,allFin_iff] at h
  obtain ⟨⟨⟨⟨hl,hclass⟩,hcuts⟩,hr⟩,hm⟩ := h
  have hc : ∀ S ∈ cuts, linearCutSpecCheck P k (b+1) S = true := by simpa using hcuts
  apply noSelection_of_forbidden_first (rel P) k b (leafNoCheck_sound hl)
  intro i j hne hij hji
  have h0 : P i j = false := by cases hh : P i j <;> simp_all [rel]
  have h1 : P j i = false := by cases hh : P j i <;> simp_all [rel]
  have hh := hm i j
  simp [hne,h0,h1] at hh
  cases he : reps[pick i j]? with
  | none => simp [he] at hh
  | some pair =>
    rcases pair with ⟨u,v⟩
    rw [he] at hh
    obtain ⟨hhp,hget⟩ := Array.getElem?_eq_some_iff.mp he
    have hrep := hr (pick i j) (List.mem_range.mpr hhp)
    rw [he] at hrep
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hrep hh
    have hi : Twins P i u := (twinsB_sound (hclass i)).trans
      (hh.1 ▸ (twinsB_sound (hclass u)).symm)
    have hj : Twins P j v := (twinsB_sound (hclass j)).trans
      (hh.2 ▸ (twinsB_sound (hclass v)).symm)
    exact twinPair_forbidden hne hrep.1 hi hj
      (maskLocalCheck_sound hp hrep.1 hc hrep.2)


#print axioms maskClassFirstCheck_sound
end SelectionProjection.Certificate
