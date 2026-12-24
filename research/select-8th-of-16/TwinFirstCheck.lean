import FirstRuleCheck
namespace SelectionProjection.Certificate

theorem twinPair_forbidden {n : ℕ} {P : Matrix n} {i j u v : Fin n} {k b : ℕ}
    (hij : i ≠ j) (huv : u ≠ v) (hi : Twins P i u) (hj : Twins P j v)
    (h : ∀ a t : Tree n, ¬ selectsWithin (.cmp u v a t) (rel P) k b) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel P) k b := by
  obtain ⟨f,hfi,hfj,hf⟩ := twinPair_auto hij huv hi hj
  intro a t ht
  have hh := selectsWithin_rename (.cmp i j a t) f (rel P) (rel P) k b
    (fun x y hxy => (hf x y).mp hxy) ht
  simp only [Tree.rename,hfi,hfj] at hh
  exact h (a.rename f) (t.rename f) hh

def twinFirstCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n)
    (k b : ℕ) (reps : Array (Fin n × Fin n))
    (pick : Fin n → Fin n → ℕ) (choice : ℕ → FirstRule) : Bool :=
  leafNoCheck P k &&
  (List.range reps.size).all (fun r =>
    match reps[r]? with
    | none => false
    | some (i,j) => decide (i ≠ j) && firstRuleCheck prior P k (b+1) i j (choice r)) &&
  allFin n (fun i => allFin n (fun j =>
    if i == j || P i j || P j i then true else
      match reps[pick i j]? with
      | none => false
      | some (u,v) => twinsB P i u && twinsB P j v))

theorem twinFirstCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {reps : Array (Fin n × Fin n)}
    {pick : Fin n → Fin n → ℕ} {choice : ℕ → FirstRule}
    (hp : ∀ q ∈ prior, q.Sound)
    (h : twinFirstCheck prior P k b reps pick choice = true) : Hard P k (b+1) := by
  simp only [twinFirstCheck,Bool.and_eq_true,List.all_eq_true,allFin_iff] at h
  obtain ⟨⟨hl,hr⟩,hm⟩ := h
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
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hrep hh
    exact twinPair_forbidden hne hrep.1 (twinsB_sound hh.1) (twinsB_sound hh.2)
      (firstRuleCheck_sound hp hrep.1 hrep.2)

#print axioms twinPair_forbidden
#print axioms twinFirstCheck_sound
end SelectionProjection.Certificate
