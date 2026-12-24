import TwinPairCheck
import FastProjection
namespace SelectionProjection.Certificate

/-- Every incomparable pair must map to a checked representative. The
expensive hard-child reference is verified once per representative, not
once per raw comparison. -/
def twinGeneralCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n)
    (k b : ℕ) (reps : Array (Fin n × Fin n))
    (pick : Fin n → Fin n → ℕ) (choice : ℕ → Bool × GeneralRef) : Bool :=
  leafNoCheck P k &&
  (List.range reps.size).all (fun r =>
    match reps[r]? with
    | none => false
    | some (i,j) =>
      let (side,ref) := choice r
      decide (i ≠ j) && (if side then fastGeneralRefCheck prior (addEdge P i j) k b ref else
        fastGeneralRefCheck prior (addEdge P j i) k b ref)) &&
  allFin n (fun i => allFin n (fun j =>
    if i == j || P i j || P j i then true else
      match reps[pick i j]? with
      | none => false
      | some (u,v) => twinsB P i u && twinsB P j v))

theorem twinGeneralCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {reps : Array (Fin n × Fin n)}
    {pick : Fin n → Fin n → ℕ} {choice : ℕ → Bool × GeneralRef}
    (hp : ∀ q ∈ prior, q.Sound)
    (h : twinGeneralCheck prior P k b reps pick choice = true) : Hard P k (b+1) := by
  simp only [twinGeneralCheck,Bool.and_eq_true,List.all_eq_true,allFin_iff] at h
  obtain ⟨⟨hl,hr⟩,hm⟩ := h
  apply refutation_step (rel P) k b (leafNoCheck_sound hl)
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
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hrep hh
    have hi := twinsB_sound hh.1
    have hj := twinsB_sound hh.2
    cases hc : choice (pick i j) with
    | mk side ref =>
      rw [hc] at hrep
      cases side
      · right
        apply twinPair_hard hne.symm hrep.1.symm hj hi
        exact noSelection_weaken (branch_le_addEdge P v u) (fastGeneralRefCheck_sound hp hrep.2)
      · left
        apply twinPair_hard hne hrep.1 hi hj
        exact noSelection_weaken (branch_le_addEdge P u v) (fastGeneralRefCheck_sound hp hrep.2)

#print axioms twinGeneralCheck_sound
end SelectionProjection.Certificate
