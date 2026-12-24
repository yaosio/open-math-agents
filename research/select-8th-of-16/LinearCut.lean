import FastProjection
namespace SelectionProjection.Certificate

/-- A reverse lookup checks the inverse of each retained key once,
rather than considering all possible retained indices. -/
def CutData.linearValidB {n m : ℕ} (C : CutData n m) : Bool :=
  allFin n (fun i => !(C.d.testBit i.val && C.u.testBit i.val)) &&
  allFin n (fun i => (C.keep i).isSome == (!C.d.testBit i.val && !C.u.testBit i.val)) &&
  allFin m (fun j => C.keep (C.embed j) == some j) &&
  allFin n (fun i => match C.keep i with
    | none => true
    | some j => C.embed j == i) &&
  decide (countFin n (fun i => C.d.testBit i.val) + m +
          countFin n (fun i => C.u.testBit i.val) = n)

theorem CutData.linearValidB_sound {n m : ℕ} {C : CutData n m}
    (h : C.linearValidB = true) : C.valid := by
  simp only [CutData.linearValidB,Bool.and_eq_true,allFin_iff] at h
  obtain ⟨⟨⟨⟨hd,hk⟩,hr⟩,hb⟩,hc⟩ := h
  apply CutData.validB_sound
  simp only [CutData.validB,Bool.and_eq_true,allFin_iff]
  refine ⟨⟨⟨⟨hd,hk⟩,hr⟩,?_⟩,hc⟩
  intro i j
  cases he : C.keep i with
  | none => simp [he]
  | some a =>
    have hh := hb i
    rw [he] at hh
    simp only [beq_iff_eq] at hh
    by_cases h : a=j
    · subst a
      simp [he,hh]
    · simp [he,h]
#print axioms CutData.linearValidB_sound
end SelectionProjection.Certificate
