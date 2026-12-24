import WordPoset
namespace SelectionProjection.Certificate
theorem wordMax_insert_eq {n : ℕ} {P : Matrix n} {pred succ : Fin n → ℕ}
    (hw : wordValid P pred succ = true) (mask : ℕ) (e : Fin n) :
    wordMax succ (mask ||| 2^e.val) = maxCount P mask e := by
  rw [wordMax_eq hw]
  unfold maxMaskCount maxCount
  simp only [Nat.testBit_or,Nat.testBit_two_pow,beq_iff_eq]
  congr 1
  funext i
  have h (u : Fin n) : decide (e.val = u.val) = (u == e) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,beq_iff_eq]
    constructor
    · intro h
      exact Fin.ext h.symm
    · intro h
      exact congrArg Fin.val h.symm
  simp only [h]

def wordKeyCheck {n : ℕ} (P : Matrix n) (pred succ : Fin n → ℕ)
    (k b mask : ℕ) (e : Fin n) : Bool :=
  wordValid P pred succ && wordPoset succ && decide (k<n) &&
  wordDown pred k mask && !mask.testBit e.val &&
  decide (pred e &&& mask = pred e) &&
  decide (b < wordMax succ (mask ||| 2^e.val) - 1 + (wordMin pred mask - 1))

theorem wordKeyCheck_sound {n : ℕ} {P : Matrix n} {pred succ : Fin n → ℕ}
    {k b mask : ℕ} {e : Fin n}
    (h : wordKeyCheck P pred succ k b mask e = true) : Hard P k b := by
  simp only [wordKeyCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hw,hp⟩,hk⟩,hd⟩,he⟩,hm⟩,hb⟩ := h
  have hv := wordValid_sound hw
  have hpos := wordPoset_sound (fun i j => (hv.2 i j).1) hp
  rw [wordDown_eq hw] at hd
  simp only [downMaskCheck,Bool.and_eq_true,decide_eq_true_eq,allFin_iff] at hd
  apply fastKeyCheck_sound (mask:=mask) (e:=e)
  simp only [fastKeyCheck,Bool.and_eq_true,decide_eq_true_eq,allFin_iff]
  refine ⟨⟨⟨⟨⟨⟨hpos,hk⟩,hd.1.2⟩,?_⟩,he⟩,?_⟩,?_⟩
  · exact hd.2
  · intro i
    have ht := (and_eq_left_iff_bits _ _).mp hm i.val
    rw [←(hv.2 e i).2] at ht
    cases hi : P i e
    · simp
    · simp [ht hi]
  · rw [←wordMax_insert_eq hw,←wordMin_eq hw]
    exact hb
#print axioms wordKeyCheck_sound
end SelectionProjection.Certificate
