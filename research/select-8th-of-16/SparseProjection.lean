import SparseReference
import LinearProjection
import PermutationMask
namespace SelectionProjection.Certificate

def sparsePredCheck (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,r => r == 0
  | fuel+1,r => if r == 0 then true else
    let j := r.log2
    f j && sparsePredCheck f fuel (r ^^^ 2^j)

theorem sparsePredCheck_sound {f : ℕ → Bool} {fuel r : ℕ}
    (h : sparsePredCheck f fuel r = true) :
    ∀ j,r.testBit j = true → f j = true := by
  induction fuel generalizing r with
  | zero =>
    simp [sparsePredCheck] at h
    subst r
    simp
  | succ fuel ih =>
    by_cases hr : r=0
    · subst r
      simp
    · simp only [sparsePredCheck,beq_iff_eq,if_neg hr,Bool.and_eq_true] at h
      intro j hj
      by_cases he : r.log2=j
      · simpa [he] using h.1
      · apply ih h.2 j
        simp [Nat.testBit_xor,Nat.testBit_two_pow,he,hj]

/-- A packed ideal/filter test uses one word intersection per row.
Topological-order validity inspects only edges, and the order's
injectivity is checked with an occupancy mask. -/
def sparseProjectionCheck {n m : ℕ} (P : Array ℕ) (C : CutData n m)
    (k b c : ℕ) : Bool :=
  if hn : 0<n then
    C.linearValidB &&
    permutationMaskCheck C.z &&
    allFin n (fun i => sparsePredCheck
      (fun j => decide (C.z i < C.z ⟨j%n,Nat.mod_lt _ hn⟩)) n P[i.val]!) &&
    allFin n (fun i => C.d.testBit i.val || decide (P[i.val]! &&& C.d = 0)) &&
    allFin n (fun i => !C.u.testBit i.val || decide (P[i.val]! &&& C.u = P[i.val]!)) &&
    decide (countFin n (fun i => C.d.testBit i.val) ≤ k ∧
      k < countFin n (fun i => C.d.testBit i.val) + m ∧
      c ≤ C.xCount (decode n P) + C.yCount (decode n P) ∧ c ≤ b)
  else false

theorem sparseProjectionCheck_valid {n m : ℕ} {P : Array ℕ} {C : CutData n m}
    {k b c : ℕ} (h : sparseProjectionCheck P C k b c = true) :
    linearProjectionCheck (decode n P) C k b c = true := by
  unfold sparseProjectionCheck at h
  split at h
  · rename_i hn
    simp only [Bool.and_eq_true,allFin_iff,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hv,hi⟩,hz⟩,hd⟩,hu⟩,hc⟩ := h
    have hinj := permutationMaskCheck_injective hi
    simp only [linearProjectionCheck,Bool.and_eq_true,allFin_iff,decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hv,?_⟩,?_⟩,?_⟩,?_⟩,hc⟩
    · intro i j
      by_cases he : C.z i=C.z j
      · simp [hinj he]
      · simp [he]
    · intro i j
      cases hp : decode n P i j
      · simp [hp]
      · have hh := sparsePredCheck_sound (hz i) j.val hp
        simpa [hp,Nat.mod_eq_of_lt j.isLt] using hh
    · intro i j
      cases hp : decode n P i j
      · simp [hp]
      · cases hj : C.d.testBit j.val
        · simp [hp,hj]
        · cases hi' : C.d.testBit i.val
          · have hzero : P[i.val]! &&& C.d = 0 := by simpa [hi'] using hd i
            have hf := (and_eq_zero_iff_bits _ _).mp hzero j.val hp
            simp [hj] at hf
          · simp [hp,hj,hi']
    · intro i j
      cases hp : decode n P i j
      · simp [hp]
      · cases hi' : C.u.testBit i.val
        · simp [hp,hi']
        · have he : P[i.val]! &&& C.u = P[i.val]! := by simpa [hi'] using hu i
          have hj := (and_eq_left_iff_bits _ _).mp he j.val hp
          simp [hp,hi',hj]
  · contradiction
#print axioms sparseProjectionCheck_valid
end SelectionProjection.Certificate
