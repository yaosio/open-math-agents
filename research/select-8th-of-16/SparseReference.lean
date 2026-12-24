import NatReference
namespace SelectionProjection.Certificate

/-- Sparse bit traversal. Fuel bounds computation, and acceptance
requires exhausting the row. In contrast to an n-by-n matrix scan,
only set bits in sparse rows are visited (and one terminal check).
No unverified assertion about log2 is needed for soundness. -/
def sparseRowCheck (f : ℕ → ℕ) (q : ℕ) : ℕ → ℕ → Bool
  | 0,r => r == 0
  | fuel+1,r => if r == 0 then true else
      let j := r.log2
      q.testBit (f j) && sparseRowCheck f q fuel (r ^^^ 2^j)

theorem sparseRowCheck_sound {f : ℕ → ℕ} {q fuel r : ℕ}
    (h : sparseRowCheck f q fuel r = true) :
    ∀ j,r.testBit j = true → q.testBit (f j) = true := by
  induction fuel generalizing r with
  | zero =>
    simp [sparseRowCheck] at h
    subst r
    simp
  | succ fuel ih =>
    by_cases hr : r=0
    · subst r
      simp
    · simp only [sparseRowCheck,beq_iff_eq,if_neg hr,Bool.and_eq_true] at h
      intro j hj
      by_cases he : r.log2=j
      · simpa [he] using h.1
      · apply ih h.2 j
        simp [Nat.testBit_xor,Nat.testBit_two_pow,he,hj]

def sparseRenameCheck (n : ℕ) (P Q perm : Array ℕ) : Bool :=
  let f := fun i => perm[i]!%n
  let full := imageWordList (fun _ => true) f (List.range n)
  allNat n (fun i => full.testBit i) &&
  allNat n (fun i => sparseRowCheck f Q[f i]! n P[i]!)

theorem sparseRenameCheck_valid {n : ℕ} {P Q perm : Array ℕ}
    (hn : 0<n) (h : sparseRenameCheck n P Q perm = true) :
    fastRenameCheck (decode n P) (decode n Q)
      (fun i => ⟨perm[i.val]!%n,Nat.mod_lt _ hn⟩) = true := by
  let f : Fin n → Fin n := fun i => ⟨perm[i.val]!%n,Nat.mod_lt _ hn⟩
  simp only [sparseRenameCheck,Bool.and_eq_true,allNat_iff] at h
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
    · have hh := sparseRowCheck_sound (h.2 i) j.val hp
      simp only [hp,Bool.not_true,Bool.false_or]
      exact hh

def sparseRefCheckL (lookup : ClaimLookup) (n : ℕ) (P : Array ℕ)
    (k b : ℕ) (R : GeneralRef) : Bool :=
  match lookup R.index with
  | none => false
  | some q => decide (q.n=n ∧ q.k=k ∧ b≤q.b) &&
    sparseRenameCheck n P q.rows R.permutation

theorem sparseRefCheckL_sound {lookup : ClaimLookup} {n : ℕ} {P : Array ℕ}
    {k b : ℕ} {R : GeneralRef} (hn : 0<n) (hp : LookupSound lookup)
    (h : sparseRefCheckL lookup n P k b R = true) : Hard (decode n P) k b := by
  unfold sparseRefCheckL at h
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
    exact fastRenameCheck_sound (sparseRenameCheck_valid hn hr) hh

#print axioms sparseRefCheckL_sound
#print axioms sparseRenameCheck_valid
end SelectionProjection.Certificate
