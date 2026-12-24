import FastReference
import TwinOrbits
namespace SelectionProjection.Certificate

def Twins {n : ℕ} (P : Matrix n) (i j : Fin n) : Prop :=
  (∀ x, P i x = P j x) ∧ (∀ x, P x i = P x j)

theorem Twins.refl {n : ℕ} (P : Matrix n) (i : Fin n) : Twins P i i :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem Twins.symm {n : ℕ} {P : Matrix n} {i j : Fin n} (h : Twins P i j) : Twins P j i :=
  ⟨fun x => (h.1 x).symm,fun x => (h.2 x).symm⟩

theorem Twins.trans {n : ℕ} {P : Matrix n} {i j l : Fin n}
    (h : Twins P i j) (g : Twins P j l) : Twins P i l :=
  ⟨fun x => (h.1 x).trans (g.1 x), fun x => (h.2 x).trans (g.2 x)⟩

def twinsB {n : ℕ} (P : Matrix n) (i j : Fin n) : Bool :=
  allFin n (fun x => (P i x == P j x) && (P x i == P x j))

theorem twinsB_sound {n : ℕ} {P : Matrix n} {i j : Fin n}
    (h : twinsB P i j = true) : Twins P i j := by
  have hh := allFin_iff.mp h
  simp only [Bool.and_eq_true,beq_iff_eq] at hh
  exact ⟨fun x => (hh x).1,fun x => (hh x).2⟩

theorem Twins.swap_auto {n : ℕ} {P : Matrix n} {i u : Fin n} (h : Twins P i u) :
    ∀ x y, rel P x y ↔ rel P (Equiv.swap i u x) (Equiv.swap i u y) := by
  apply twin_swap_preserves
  · intro x
    simp [rel,h.1 x]
  · intro x
    simp [rel,h.2 x]

theorem Twins.swap_self {n : ℕ} {P : Matrix n} {i u : Fin n} (h : Twins P i u)
    (x : Fin n) : Twins P x (Equiv.swap i u x) := by
  rw [Equiv.swap_apply_def]
  split_ifs with hi hu
  · subst x
    exact h
  · subst x
    exact h.symm
  · exact Twins.refl P x

/-- A pair can be transported to any distinct pair with matching twin
classes using at most two disjoint-or-overlapping label swaps. -/
theorem twinPair_auto {n : ℕ} {P : Matrix n} {i j u v : Fin n}
    (hij : i ≠ j) (huv : u ≠ v) (hi : Twins P i u) (hj : Twins P j v) :
    ∃ f : Equiv.Perm (Fin n), f i = u ∧ f j = v ∧
      ∀ x y, rel P x y ↔ rel P (f x) (f y) := by
  let f := Equiv.swap i u
  have hfi : f i = u := by simp [f]
  have hfju : f j ≠ u := fun h => hij (f.injective (hfi.trans h.symm))
  have htw : Twins P (f j) v := (hi.swap_self j).symm.trans hj
  let g := Equiv.swap (f j) v
  refine ⟨f.trans g,?_,?_,?_⟩
  · change g (f i) = u
    rw [hfi]
    simp [g,Equiv.swap_apply_def,hfju.symm,huv]
  · change g (f j) = v
    simp [g]
  · intro x y
    exact (hi.swap_auto x y).trans (htw.swap_auto (f x) (f y))

/-- Hardness of a single ordered outcome transfers via the twin pair map. -/
theorem twinPair_hard {n : ℕ} {P : Matrix n} {i j u v : Fin n} {k b : ℕ}
    (hij : i ≠ j) (huv : u ≠ v) (hi : Twins P i u) (hj : Twins P j v)
    (h : ¬ ∃ t : Tree n, selectsWithin t (leftBranch (rel P) u v) k b) :
    ¬ ∃ t : Tree n, selectsWithin t (leftBranch (rel P) i j) k b := by
  obtain ⟨f,hfi,hfj,hf⟩ := twinPair_auto hij huv hi hj
  intro ht
  apply h
  have hh := (branch_orbit_iff (rel P) f hf i j k b).mp ht
  simpa only [hfi,hfj] using hh

/-- Every incomparable pair must map to a checked representative. The
expensive hard-child reference is verified once per representative, not
once per raw comparison. -/
def twinBranchCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n)
    (k b : ℕ) (reps : Array (Fin n × Fin n))
    (pick : Fin n → Fin n → ℕ) (choice : ℕ → Bool × Reference n) : Bool :=
  leafNoCheck P k &&
  (List.range reps.size).all (fun r =>
    match reps[r]? with
    | none => false
    | some (i,j) =>
      let (side,ref) := choice r
      decide (i ≠ j) && (if side then fastRefCheck prior (addEdge P i j) k b ref else
        fastRefCheck prior (addEdge P j i) k b ref)) &&
  allFin n (fun i => allFin n (fun j =>
    if i == j || P i j || P j i then true else
      match reps[pick i j]? with
      | none => false
      | some (u,v) => twinsB P i u && twinsB P j v))

theorem twinBranchCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {reps : Array (Fin n × Fin n)}
    {pick : Fin n → Fin n → ℕ} {choice : ℕ → Bool × Reference n}
    (hp : ∀ q ∈ prior, q.Sound)
    (h : twinBranchCheck prior P k b reps pick choice = true) : Hard P k (b+1) := by
  simp only [twinBranchCheck,Bool.and_eq_true,List.all_eq_true,allFin_iff] at h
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
        exact noSelection_weaken (branch_le_addEdge P v u) (fastRefCheck_sound prior _ _ _ ref hp hrep.2)
      · left
        apply twinPair_hard hne hrep.1 hi hj
        exact noSelection_weaken (branch_le_addEdge P u v) (fastRefCheck_sound prior _ _ _ ref hp hrep.2)

#print axioms twinPair_auto
#print axioms twinBranchCheck_sound
end SelectionProjection.Certificate
