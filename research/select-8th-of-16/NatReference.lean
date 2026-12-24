import RawRows
import LookupRules
namespace SelectionProjection.Certificate

def imageWordList (sel : ℕ → Bool) (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | j::js =>
    let rest := imageWordList sel f js
    if sel j then rest ||| 2^(f j) else rest

theorem imageWordList_has {sel : ℕ → Bool} {f : ℕ → ℕ}
    {js : List ℕ} {j : ℕ} (hj : j ∈ js) (hs : sel j = true) :
    (imageWordList sel f js).testBit (f j) = true := by
  induction js with
  | nil => simp at hj
  | cons x xs ih =>
    rw [imageWordList]
    rcases List.mem_cons.mp hj with rfl|h
    · simp [hs,Nat.testBit_or,Nat.testBit_two_pow]
    · have hh := ih h
      split <;> simp [Nat.testBit_or,hh]

theorem imageWordList_preimage {sel : ℕ → Bool} {f : ℕ → ℕ}
    {js : List ℕ} {i : ℕ}
    (h : (imageWordList sel f js).testBit i = true) :
    ∃ j ∈ js, sel j = true ∧ f j = i := by
  induction js with
  | nil => simp [imageWordList] at h
  | cons x xs ih =>
    rw [imageWordList] at h
    split at h
    · rename_i hx
      simp only [Bool.or_eq_true,Nat.testBit_or,Nat.testBit_two_pow,
        decide_eq_true_eq] at h
      rcases h with h|h
      · obtain ⟨j,hj,hs,he⟩ := ih h
        exact ⟨j,List.mem_cons_of_mem _ hj,hs,he⟩
      · exact ⟨x,List.mem_cons_self,hx,h⟩
    · obtain ⟨j,hj,hs,he⟩ := ih h
      exact ⟨j,List.mem_cons_of_mem _ hj,hs,he⟩

/-- All computation uses natural-indexed packed rows. The theorem
turns the successful Boolean tests into a semantic renaming. -/
def natRenameCheck (n : ℕ) (P Q perm : Array ℕ) : Bool :=
  let f := fun i => perm[i]!%n
  let js := List.range n
  let full := imageWordList (fun _ => true) f js
  allNat n (fun i => full.testBit i) &&
  allNat n (fun i =>
    let a := imageWordList (fun j => (P[i]!).testBit j) f js
    decide (a &&& Q[f i]! = a))

theorem natRenameCheck_valid {n : ℕ} {P Q perm : Array ℕ}
    (hn : 0<n) (h : natRenameCheck n P Q perm = true) :
    fastRenameCheck (decode n P) (decode n Q)
      (fun i => ⟨perm[i.val]!%n,Nat.mod_lt _ hn⟩) = true := by
  let f : Fin n → Fin n := fun i => ⟨perm[i.val]!%n,Nat.mod_lt _ hn⟩
  simp only [natRenameCheck,Bool.and_eq_true,allNat_iff,decide_eq_true_eq] at h
  have hs : Function.Surjective f := by
    intro i
    obtain ⟨j,hj,_,he⟩ := imageWordList_preimage (h.1 i)
    have hjn := List.mem_range.mp hj
    exact ⟨⟨j,hjn⟩,Fin.ext he⟩
  have hi := Finite.injective_iff_surjective.mpr hs
  change fastRenameCheck (decode n P) (decode n Q) f = true
  simp only [fastRenameCheck,Bool.and_eq_true,allFin_iff]
  constructor
  · intro i j
    by_cases hij : f i=f j
    · have he := hi hij
      simp [he]
    · simp [hij]
  · intro i j
    cases hp : decode n P i j
    · simp [hp]
    · have hj : j.val ∈ List.range n := List.mem_range.mpr j.isLt
      have hh := imageWordList_has (f:=fun z=>perm[z]!%n) hj hp
      have hw := (and_eq_left_iff_bits _ _).mp (h.2 i) (f j).val hh
      simp only [hp,Bool.not_true,Bool.false_or]
      exact hw

def natRefCheckL (lookup : ClaimLookup) (n : ℕ) (P : Array ℕ)
    (k b : ℕ) (R : GeneralRef) : Bool :=
  match lookup R.index with
  | none => false
  | some q => decide (q.n=n ∧ q.k=k ∧ b≤q.b) &&
    natRenameCheck n P q.rows R.permutation

theorem natRefCheckL_sound {lookup : ClaimLookup} {n : ℕ} {P : Array ℕ}
    {k b : ℕ} {R : GeneralRef} (hn : 0<n) (hp : LookupSound lookup)
    (h : natRefCheckL lookup n P k b R = true) : Hard (decode n P) k b := by
  unfold natRefCheckL at h
  split at h
  · contradiction
  · rename_i q he
    have hq := hp R.index q he
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hnq,hk,hb⟩,hr⟩ := h
    have hh : Hard (decode n q.rows) k b := by
      have h0 : Hard (decode q.n q.rows) q.k q.b := hq
      cases q with
      | mk m j w rows =>
        dsimp at hnq hk hb h0 ⊢
        subst m;subst j
        exact budget_weaken hb h0
    exact fastRenameCheck_sound (natRenameCheck_valid hn hr) hh

#print axioms natRefCheckL_sound
end SelectionProjection.Certificate
