import LinearCut
namespace SelectionProjection.Certificate
open Finset
def linearProjectionCheck {n m : ℕ} (P : Matrix n) (C : CutData n m) (k b c : ℕ) : Bool :=
  C.linearValidB &&
  allFin n (fun i => allFin n (fun j => !(C.z i == C.z j) || i == j)) &&
  allFin n (fun i => allFin n (fun j => !P i j || decide (C.z i < C.z j))) &&
  allFin n (fun i => allFin n (fun j => !(P i j && C.d.testBit j.val) || C.d.testBit i.val)) &&
  allFin n (fun i => allFin n (fun j => !(P i j && C.u.testBit i.val) || C.u.testBit j.val)) &&
  decide (countFin n (fun i => C.d.testBit i.val) ≤ k ∧
    k < countFin n (fun i => C.d.testBit i.val) + m ∧
    c ≤ C.xCount P + C.yCount P ∧ c ≤ b)

theorem linearProjectionCheck_valid {n m : ℕ} {P : Matrix n} {C : CutData n m}
    {k b c : ℕ} (h : linearProjectionCheck P C k b c = true) :
    projectionCheck P C k b c = true := by
  simp only [linearProjectionCheck,Bool.and_eq_true,allFin_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hv,hi⟩,hz⟩,hd⟩,hu⟩,hc⟩ := h
  apply decide_eq_true
  refine ⟨CutData.linearValidB_sound hv,?_,?_,?_,?_,?_,?_,?_,hc.2.2.2⟩
  · intro i j hij
    simpa [hij] using hi i j
  · intro i j hP
    simpa [hP] using hz i j
  · intro i j hP hj
    have hh : C.d.testBit j.val = true := by simpa [maskSet] using hj
    simpa [hP,hh,maskSet] using hd i j
  · intro i j hP hi
    have hh : C.u.testBit i.val = true := by simpa [maskSet] using hi
    simpa [hP,hh,maskSet] using hu i j
  · simpa [countFin_eq,maskSet] using hc.1
  · simpa [countFin_eq,maskSet] using hc.2.1
  · simpa [CutData.xCount_eq,CutData.yCount_eq] using hc.2.2.1

theorem linearProjectionCheck_sound {n m : ℕ} {P : Matrix n}
    {C : CutData n m} {k b c : ℕ}
    (h : linearProjectionCheck P C k b c = true)
    (hc : Hard (C.induced P) (k-(maskSet n C.d).card) (b-c)) : Hard P k b :=
  projectionCheck_sound (linearProjectionCheck_valid h) hc

def linearGeneralRefCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (R : GeneralRef) : Bool :=
  match R.cut with
  | none => reverseRefCheck prior P k b R
  | some C =>
    if hn : 0 < n then
      let K := C.unpack hn
      linearProjectionCheck P K k b R.charge &&
      reverseRefCheck prior (K.induced P) (k-(maskSet n C.d).card) (b-R.charge) R
    else false

theorem linearGeneralRefCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {R : GeneralRef} (hp : ∀ c ∈ prior, c.Sound)
    (h : linearGeneralRefCheck prior P k b R = true) : Hard P k b := by
  unfold linearGeneralRefCheck at h
  split at h
  · exact reverseRefCheck_sound hp h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact linearProjectionCheck_sound h.1 (reverseRefCheck_sound hp h.2)
    · contradiction


#print axioms linearGeneralRefCheck_sound
end SelectionProjection.Certificate
