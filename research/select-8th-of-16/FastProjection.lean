import GeneralReference
namespace SelectionProjection.Certificate
open Finset

def CutData.validB {n m : ℕ} (C : CutData n m) : Bool :=
  allFin n (fun i => !(C.d.testBit i.val && C.u.testBit i.val)) &&
  allFin n (fun i => (C.keep i).isSome == (!C.d.testBit i.val && !C.u.testBit i.val)) &&
  allFin m (fun j => C.keep (C.embed j) == some j) &&
  allFin n (fun i => allFin m (fun j => !(C.keep i == some j) || C.embed j == i)) &&
  decide (countFin n (fun i => C.d.testBit i.val) + m +
          countFin n (fun i => C.u.testBit i.val) = n)

theorem CutData.validB_sound {n m : ℕ} {C : CutData n m}
    (h : C.validB = true) : C.valid := by
  simp only [CutData.validB,Bool.and_eq_true,allFin_iff,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hd,hk⟩,hr⟩,hb⟩,hc⟩ := h
  refine ⟨?_,?_,hr,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have hdi : C.d.testBit i.val = true := by simpa [maskSet] using hi
    have hui : C.u.testBit i.val = true := by simpa [maskSet] using hj
    have hh := hd i
    simp [hdi,hui] at hh
  · intro i
    have hh := hk i
    cases he : C.keep i <;> cases hd : C.d.testBit i.val <;> cases hu : C.u.testBit i.val <;>
      simp_all [maskSet]
  · intro i j hij
    have hh := hb i j
    simpa [hij] using hh
  · simpa [countFin_eq,maskSet] using hc

def CutData.xCount {n m : ℕ} (C : CutData n m) (P : Matrix n) : ℕ :=
  countFin n (fun i => C.d.testBit i.val &&
    allFin n (fun j => !P i j || C.u.testBit j.val))

def CutData.yCount {n m : ℕ} (C : CutData n m) (P : Matrix n) : ℕ :=
  countFin n (fun i => C.u.testBit i.val &&
    allFin n (fun j => !P j i || C.d.testBit j.val))

theorem CutData.xCount_eq {n m : ℕ} (C : CutData n m) (P : Matrix n) :
    C.xCount P = (C.X P).card := by
  rw [CutData.xCount,countFin_eq]
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,Bool.and_eq_true,allFin_iff,Bool.or_eq_true,
    Bool.not_eq_true',CutData.X,maskSet]
  constructor
  · rintro ⟨hi,hj⟩
    refine ⟨hi,?_⟩
    intro j hP
    simpa [hP] using hj j
  · rintro ⟨hi,hj⟩
    refine ⟨hi,?_⟩
    intro j
    cases hP : P i j
    · exact Or.inl rfl
    · exact Or.inr (hj j hP)

theorem CutData.yCount_eq {n m : ℕ} (C : CutData n m) (P : Matrix n) :
    C.yCount P = (C.Y P).card := by
  rw [CutData.yCount,countFin_eq]
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,Bool.and_eq_true,allFin_iff,Bool.or_eq_true,
    Bool.not_eq_true',CutData.Y,maskSet]
  constructor
  · rintro ⟨hi,hj⟩
    refine ⟨hi,?_⟩
    intro j hP
    simpa [hP] using hj j
  · rintro ⟨hi,hj⟩
    refine ⟨hi,?_⟩
    intro j
    cases hP : P j i
    · exact Or.inl rfl
    · exact Or.inr (hj j hP)

def fastProjectionCheck {n m : ℕ} (P : Matrix n) (C : CutData n m) (k b c : ℕ) : Bool :=
  C.validB &&
  allFin n (fun i => allFin n (fun j => !(C.z i == C.z j) || i == j)) &&
  allFin n (fun i => allFin n (fun j => !P i j || decide (C.z i < C.z j))) &&
  allFin n (fun i => allFin n (fun j => !(P i j && C.d.testBit j.val) || C.d.testBit i.val)) &&
  allFin n (fun i => allFin n (fun j => !(P i j && C.u.testBit i.val) || C.u.testBit j.val)) &&
  decide (countFin n (fun i => C.d.testBit i.val) ≤ k ∧
    k < countFin n (fun i => C.d.testBit i.val) + m ∧
    c ≤ C.xCount P + C.yCount P ∧ c ≤ b)

theorem fastProjectionCheck_valid {n m : ℕ} {P : Matrix n} {C : CutData n m}
    {k b c : ℕ} (h : fastProjectionCheck P C k b c = true) :
    projectionCheck P C k b c = true := by
  simp only [fastProjectionCheck,Bool.and_eq_true,allFin_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hv,hi⟩,hz⟩,hd⟩,hu⟩,hc⟩ := h
  apply decide_eq_true
  refine ⟨CutData.validB_sound hv,?_,?_,?_,?_,?_,?_,?_,hc.2.2.2⟩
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

theorem fastProjectionCheck_sound {n m : ℕ} {P : Matrix n}
    {C : CutData n m} {k b c : ℕ}
    (h : fastProjectionCheck P C k b c = true)
    (hc : Hard (C.induced P) (k-(maskSet n C.d).card) (b-c)) : Hard P k b :=
  projectionCheck_sound (fastProjectionCheck_valid h) hc

def fastGeneralRefCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (R : GeneralRef) : Bool :=
  match R.cut with
  | none => reverseRefCheck prior P k b R
  | some C =>
    if hn : 0 < n then
      let K := C.unpack hn
      fastProjectionCheck P K k b R.charge &&
      reverseRefCheck prior (K.induced P) (k-(maskSet n C.d).card) (b-R.charge) R
    else false

theorem fastGeneralRefCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {R : GeneralRef} (hp : ∀ c ∈ prior, c.Sound)
    (h : fastGeneralRefCheck prior P k b R = true) : Hard P k b := by
  unfold fastGeneralRefCheck at h
  split at h
  · exact reverseRefCheck_sound hp h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact fastProjectionCheck_sound h.1 (reverseRefCheck_sound hp h.2)
    · contradiction

#print axioms fastGeneralRefCheck_sound
#print axioms fastProjectionCheck_sound
end SelectionProjection.Certificate
