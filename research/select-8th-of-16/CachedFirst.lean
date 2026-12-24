import TwinFirstCheck
namespace SelectionProjection.Certificate

structure CutSpec where
  cut : PackedCut
  charge : ℕ
  deriving Inhabited

def cutSpecCheck {n : ℕ} (P : Matrix n) (k b : ℕ) (S : CutSpec) : Bool :=
  if hn : 0 < n then fastProjectionCheck P (S.cut.unpack hn) k b S.charge else false

inductive CachedFirstRule where
  | direct (side : Bool) (R : GeneralRef)
  | retained (idx : ℕ) (side : Bool) (R : GeneralRef)
  | extra (idx : ℕ) (R : GeneralRef)
  deriving Inhabited

def cachedLocalCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n)
    (k b : ℕ) (i j : Fin n) (cuts : Array CutSpec) (r : CachedFirstRule) : Bool :=
  if hn : 0 < n then
    match r with
    | .direct side R => firstRuleCheck prior P k b i j (.direct side R)
    | .retained idx side R =>
      match cuts[idx]? with
      | none => false
      | some S =>
        let K := S.cut.unpack hn
        match K.keep i, K.keep j with
        | some u, some v =>
          let Q := K.induced P
          let Q' := if side then addEdge Q u v else addEdge Q v u
          fastGeneralRefCheck prior Q' (k-(maskSet n K.d).card) (b-S.charge-1) R
        | _, _ => false
    | .extra idx R =>
      match cuts[idx]? with
      | none => false
      | some S =>
        let K := S.cut.unpack hn
        let p := if K.fixedB i j then (i,j) else (j,i)
        decide (K.keep i = none ∨ K.keep j = none) &&
        decide (p.1 ∈ maskSet n K.d ∨ p.2 ∈ maskSet n K.u) &&
        decide (¬(p.1 ∈ K.X P ∧ p.2 ∉ maskSet n K.u)) &&
        decide (¬(p.2 ∈ K.Y P ∧ p.1 ∉ maskSet n K.d)) &&
        fastGeneralRefCheck prior (K.induced P) (k-(maskSet n K.d).card) (b-S.charge-1) R
  else false

theorem cachedLocalCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {i j : Fin n} {cuts : Array CutSpec} {r : CachedFirstRule}
    (hp : ∀ q ∈ prior, q.Sound) (hne : i ≠ j)
    (hcuts : ∀ S ∈ cuts, cutSpecCheck P k b S = true)
    (h : cachedLocalCheck prior P k b i j cuts r = true) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel P) k b := by
  by_cases hn : 0 < n
  · cases r <;> simp only [cachedLocalCheck,dif_pos hn] at h
    case direct side R => exact firstRuleCheck_sound hp hne h
    case retained idx side R =>
      split at h
      · contradiction
      · rename_i S he
        have hv := hcuts S (Array.mem_iff_getElem?.mpr ⟨idx,he⟩)
        simp only [cutSpecCheck,dif_pos hn] at hv
        apply firstRuleCheck_sound (r:=.retained S.cut S.charge side R) hp hne
        simp only [firstRuleCheck,dif_pos hn,Bool.and_eq_true]
        refine ⟨hv,?_⟩
        let K := S.cut.unpack hn
        cases hi : K.keep i <;> cases hj : K.keep j <;>
          simp [K, hi, hj] at h ⊢ <;> exact h
    case extra idx R =>
      split at h
      · contradiction
      · rename_i S he
        have hv := hcuts S (Array.mem_iff_getElem?.mpr ⟨idx,he⟩)
        simp only [cutSpecCheck,dif_pos hn] at hv
        apply firstRuleCheck_sound (r:=.extra S.cut S.charge R) hp hne
        simp only [firstRuleCheck,dif_pos hn,Bool.and_eq_true] at *
        exact ⟨⟨⟨⟨⟨hv,h.1.1.1.1⟩,h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2⟩
  · simp [cachedLocalCheck,hn] at h

def cachedFirstCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n)
    (k b : ℕ) (cuts : Array CutSpec) (reps : Array (Fin n × Fin n))
    (pick : Fin n → Fin n → ℕ) (choice : ℕ → CachedFirstRule) : Bool :=
  leafNoCheck P k &&
  cuts.toList.all (cutSpecCheck P k (b+1)) &&
  (List.range reps.size).all (fun r =>
    match reps[r]? with
    | none => false
    | some (i,j) => decide (i ≠ j) && cachedLocalCheck prior P k (b+1) i j cuts (choice r)) &&
  allFin n (fun i => allFin n (fun j =>
    if i == j || P i j || P j i then true else
      match reps[pick i j]? with
      | none => false
      | some (u,v) => twinsB P i u && twinsB P j v))

theorem cachedFirstCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {cuts : Array CutSpec} {reps : Array (Fin n × Fin n)}
    {pick : Fin n → Fin n → ℕ} {choice : ℕ → CachedFirstRule}
    (hp : ∀ q ∈ prior, q.Sound)
    (h : cachedFirstCheck prior P k b cuts reps pick choice = true) : Hard P k (b+1) := by
  simp only [cachedFirstCheck,Bool.and_eq_true,List.all_eq_true,allFin_iff] at h
  obtain ⟨⟨⟨hl,hcuts⟩,hr⟩,hm⟩ := h
  have hc : ∀ S ∈ cuts, cutSpecCheck P k (b+1) S = true := by simpa using hcuts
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
      (cachedLocalCheck_sound hp hrep.1 hc hrep.2)

#print axioms cachedLocalCheck_sound
#print axioms cachedFirstCheck_sound
end SelectionProjection.Certificate
