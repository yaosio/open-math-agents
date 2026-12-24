import FastPhi
namespace SelectionProjection.Certificate

theorem and_eq_left_iff_bits (a b : ℕ) :
    a &&& b = a ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  constructor
  · intro h i ha
    have he := congrArg (fun m : ℕ => m.testBit i) h
    simpa [Nat.testBit_and,ha] using he
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases ha : a.testBit i
    · simp
    · simp [h i ha]

theorem and_eq_zero_iff_bits (a b : ℕ) :
    a &&& b = 0 ↔ ∀ i, a.testBit i = true → b.testBit i = false := by
  constructor
  · intro h i ha
    have he := congrArg (fun m : ℕ => m.testBit i) h
    simpa [Nat.testBit_and,ha] using he
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases ha : a.testBit i
    · simp
    · simp [h i ha]

theorem and_eq_left_iff_fin {n a b : ℕ} (ha : a < 2^n) :
    a &&& b = a ↔ ∀ i : Fin n, a.testBit i.val = true → b.testBit i.val = true := by
  rw [and_eq_left_iff_bits]
  constructor
  · intro h i hi
    exact h i.val hi
  · intro h i hi
    by_cases hn : i < n
    · exact h ⟨i,hn⟩ hi
    · have ht : a < 2^i := ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow ht] at hi

theorem and_eq_zero_iff_fin {n a b : ℕ} (ha : a < 2^n) :
    a &&& b = 0 ↔ ∀ i : Fin n, a.testBit i.val = true → b.testBit i.val = false := by
  rw [and_eq_zero_iff_bits]
  constructor
  · intro h i hi
    exact h i.val hi
  · intro h i hi
    by_cases hn : i < n
    · exact h ⟨i,hn⟩ hi
    · have ht : a < 2^i := ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow ht] at hi

def wordValid {n : ℕ} (P : Matrix n) (pred succ : Fin n → ℕ) : Bool :=
  allFin n (fun i => decide (pred i < 2^n ∧ succ i < 2^n)) &&
  allFin n (fun i => allFin n (fun j => (P i j == (succ i).testBit j.val) &&
     (P j i == (pred i).testBit j.val)))

theorem wordValid_sound {n : ℕ} {P : Matrix n} {pred succ : Fin n → ℕ}
    (h : wordValid P pred succ = true) :
    (∀ i, pred i < 2^n ∧ succ i < 2^n) ∧
    (∀ i j, P i j = (succ i).testBit j.val ∧ P j i = (pred i).testBit j.val) := by
  simpa only [wordValid,Bool.and_eq_true,allFin_iff,decide_eq_true_eq,beq_iff_eq] using h

def wordDown {n : ℕ} (pred : Fin n → ℕ) (k mask : ℕ) : Bool :=
  decide (mask < 2^n) && decide (countFin n (fun i => mask.testBit i.val) = k) &&
  allFin n (fun i => !mask.testBit i.val || decide (pred i &&& mask = pred i))

theorem wordDown_eq {n : ℕ} {P : Matrix n} {pred succ : Fin n → ℕ}
    (hw : wordValid P pred succ = true) (k mask : ℕ) :
    wordDown pred k mask = downMaskCheck P k mask := by
  obtain ⟨hsize,he⟩ := wordValid_sound hw
  apply Bool.eq_iff_iff.mpr
  simp only [wordDown,downMaskCheck,Bool.and_eq_true,decide_eq_true_eq,allFin_iff,
    Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨ha,hb⟩,hc⟩
    refine ⟨⟨ha,hb⟩,?_⟩
    intro i j
    rcases hc j with h|h
    · simp [h]
    · have hh := (and_eq_left_iff_fin (n:=n) (hsize j).1).mp h i
      rw [←(he j i).2] at hh
      cases hi : P i j
      · simp
      · simp [hi,hh hi]
  · rintro ⟨⟨ha,hb⟩,hc⟩
    refine ⟨⟨ha,hb⟩,?_⟩
    intro i
    cases h : mask.testBit i.val
    · exact Or.inl rfl
    · right
      apply (and_eq_left_iff_fin (n:=n) (hsize i).1).mpr
      intro j hj
      have hji : P j i = true := (he i j).2.trans hj
      simpa [hji,h] using hc j i

def wordMin {n : ℕ} (pred : Fin n → ℕ) (mask : ℕ) : ℕ :=
  countFin n fun i => !mask.testBit i.val && decide (pred i &&& mask = pred i)

def wordMax {n : ℕ} (succ : Fin n → ℕ) (mask : ℕ) : ℕ :=
  countFin n fun i => mask.testBit i.val && decide (succ i &&& mask = 0)

theorem wordMin_eq {n : ℕ} {P : Matrix n} {pred succ : Fin n → ℕ}
    (hw : wordValid P pred succ = true) (mask : ℕ) :
    wordMin pred mask = minCount P mask := by
  obtain ⟨hsize,he⟩ := wordValid_sound hw
  unfold wordMin minCount
  congr 1
  funext i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,allFin_iff,Bool.or_eq_true,Bool.not_eq_true']
  rw [and_eq_left_iff_fin (n:=n) (hsize i).1]
  constructor
  · intro h j
    have hh := h j
    rw [←(he i j).2] at hh
    cases hj : P j i
    · exact Or.inr rfl
    · exact Or.inl (hh hj)
  · intro h j hj
    rcases h j with hh|hh
    · exact hh
    · rw [(he i j).2,hj] at hh
      contradiction

theorem wordMax_eq {n : ℕ} {P : Matrix n} {pred succ : Fin n → ℕ}
    (hw : wordValid P pred succ = true) (mask : ℕ) :
    wordMax succ mask = maxMaskCount P mask := by
  obtain ⟨hsize,he⟩ := wordValid_sound hw
  unfold wordMax maxMaskCount
  congr 1
  funext i
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,allFin_iff,Bool.or_eq_true,Bool.not_eq_true']
  rw [and_eq_zero_iff_fin (n:=n) (hsize i).2]
  constructor
  · intro h j
    have hh := h j
    rw [←(he i j).1] at hh
    cases hj : P i j
    · exact Or.inr rfl
    · exact Or.inl (hh hj)
  · intro h j hj
    rcases h j with hh|hh
    · exact hh
    · rw [(he i j).1,hj] at hh
      contradiction

def wordLowerWeight {n : ℕ} (pred : Fin n → ℕ) (mask : ℕ) : ℕ :=
  let b := wordMin pred mask - 1
  2^b - (b+1)

def wordUpperWeight {n : ℕ} (succ : Fin n → ℕ) (mask : ℕ) : ℕ :=
  2^(wordMax succ mask - 1)

def wordPhiCheck {n : ℕ} (P : Matrix n) (pred succ : Fin n → ℕ)
    (k b : ℕ) (lower upper : List ℕ) : Bool :=
  wordValid P pred succ &&
  isPoset P && decide (k < n) &&
  increasing lower && increasing upper &&
  lower.all (wordDown pred k) && upper.all (wordDown pred (k+1)) &&
  decide (2^b < (lower.map (wordLowerWeight pred)).sum + (upper.map (wordUpperWeight succ)).sum)

theorem wordPhiCheck_sound {n : ℕ} {P : Matrix n} {pred succ : Fin n → ℕ}
    {k b : ℕ} {lower upper : List ℕ} (h : wordPhiCheck P pred succ k b lower upper = true) :
    Hard P k b := by
  simp only [wordPhiCheck, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hw,hp⟩,hk⟩,hL⟩,hU⟩,hl⟩,hu⟩,hb⟩ := h
  apply fastPhiCheck_sound (lower:=lower) (upper:=upper)
  simp only [fastPhiCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hp,hk⟩,hL⟩,hU⟩,?_⟩,?_⟩,?_⟩
  · intro a ha
    rw [←wordDown_eq hw]
    exact hl a ha
  · intro a ha
    rw [←wordDown_eq hw]
    exact hu a ha
  · have h1 : wordLowerWeight pred = lowerMaskWeight P := by
      funext a
      simp [wordLowerWeight,lowerMaskWeight,wordMin_eq hw]
    have h2 : wordUpperWeight succ = upperMaskWeight P := by
      funext a
      simp [wordUpperWeight,upperMaskWeight,wordMax_eq hw]
    simpa only [h1,h2] using hb

#print axioms wordPhiCheck_sound
end SelectionProjection.Certificate
