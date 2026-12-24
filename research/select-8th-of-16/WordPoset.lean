import WordMasks
namespace SelectionProjection.Certificate

/-- Test transitivity by checking containment of each successor's
entire neighborhood at once, instead of checking all triples. -/
def wordPoset {n : ℕ} (succ : Fin n → ℕ) : Bool :=
  allFin n (fun i => !(succ i).testBit i.val &&
    allFin n (fun j => !(succ i).testBit j.val ||
      decide (succ j &&& succ i = succ j)))

theorem wordPoset_sound {n : ℕ} {P : Matrix n} {succ : Fin n → ℕ}
    (he : ∀ i j, P i j = (succ i).testBit j.val)
    (h : wordPoset succ = true) : isPoset P = true := by
  simp only [wordPoset,allFin_iff,Bool.and_eq_true] at h
  simp only [isPoset,allFin_iff,Bool.and_eq_true]
  constructor
  · intro i
    simpa only [he] using (h i).1
  · intro i j l
    rw [he i j,he j l,he i l]
    cases hij : (succ i).testBit j.val
    · simp [hij]
    · cases hjl : (succ j).testBit l.val
      · simp [hij,hjl]
      · have hh := (h i).2 j
        simp [hij] at hh
        have ht := (and_eq_left_iff_bits _ _).mp hh l.val hjl
        simp [hij,hjl,ht]

def fastWordPhiCheck {n : ℕ} (P : Matrix n) (pred succ : Fin n → ℕ)
    (k b : ℕ) (lower upper : List ℕ) : Bool :=
  wordValid P pred succ &&
  wordPoset succ && decide (k < n) &&
  increasing lower && increasing upper &&
  lower.all (wordDown pred k) && upper.all (wordDown pred (k+1)) &&
  decide (2^b < (lower.map (wordLowerWeight pred)).sum + (upper.map (wordUpperWeight succ)).sum)

theorem fastWordPhiCheck_sound {n : ℕ} {P : Matrix n} {pred succ : Fin n → ℕ}
    {k b : ℕ} {lower upper : List ℕ}
    (h : fastWordPhiCheck P pred succ k b lower upper = true) : Hard P k b := by
  simp only [fastWordPhiCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hw,hp⟩,hk⟩,hL⟩,hU⟩,hl⟩,hu⟩,hb⟩ := h
  apply wordPhiCheck_sound
  simp only [wordPhiCheck,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨hw,wordPoset_sound (fun i j => (wordValid_sound hw).2 i j |>.1) hp⟩,hk⟩,hL⟩,hU⟩,hl⟩,hu⟩,hb⟩
#print axioms fastWordPhiCheck_sound
end SelectionProjection.Certificate
