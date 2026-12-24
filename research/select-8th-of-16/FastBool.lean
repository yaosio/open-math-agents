import KeyWitness
namespace SelectionProjection.Certificate
open Finset

def allFin (n : ℕ) (f : Fin n → Bool) : Bool := (List.finRange n).all f

theorem allFin_iff {n : ℕ} {f : Fin n → Bool} :
    allFin n f = true ↔ ∀ i, f i = true := by
  simp [allFin, List.all_eq_true]

def isPoset {n : ℕ} (P : Matrix n) : Bool :=
  allFin n (fun i => !P i i) &&
  allFin n (fun i => allFin n (fun j => allFin n (fun l =>
    !(P i j && P j l) || P i l)))

theorem isPoset_sound {n : ℕ} {P : Matrix n} (h : isPoset P = true) :
    (∀ i, P i i = false) ∧ (∀ i j l, P i j = true → P j l = true → P i l = true) := by
  simp only [isPoset, Bool.and_eq_true, allFin_iff, Bool.not_eq_true'] at h
  refine ⟨h.1,?_⟩
  intro i j l hi hj
  have hh := h.2 i j l
  simpa [hi,hj] using hh

def countFin (n : ℕ) (f : Fin n → Bool) : ℕ :=
  ((List.finRange n).filter f).length

theorem countFin_eq {n : ℕ} (f : Fin n → Bool) :
    countFin n f = (univ.filter fun i => f i = true).card := by
  unfold countFin
  rw [←List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp

def minCount {n : ℕ} (P : Matrix n) (mask : ℕ) : ℕ :=
  countFin n fun v => !mask.testBit v.val &&
    allFin n (fun u => mask.testBit u.val || !P u v)

def maxCount {n : ℕ} (P : Matrix n) (mask : ℕ) (e : Fin n) : ℕ :=
  countFin n fun v => (mask.testBit v.val || v == e) &&
    allFin n (fun u => !(mask.testBit u.val || u == e) || !P v u)

theorem minCount_eq {n : ℕ} (P : Matrix n) (mask : ℕ) :
    minCount P mask = (minB P (maskSet n mask)ᶜ).card := by
  unfold minCount
  rw [countFin_eq]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
    allFin_iff, Bool.or_eq_true, minB, mem_compl, maskSet]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨by simpa using h1,?_⟩
    intro u hu
    rcases h2 u with hh|hh
    · exact False.elim (hu (by simp [hh]))
    · simpa using hh
  · rintro ⟨h1,h2⟩
    refine ⟨by simpa using h1,?_⟩
    intro u
    cases h : mask.testBit u.val
    · exact Or.inr (by simpa using h2 u (by simp [h]))
    · exact Or.inl rfl

theorem maxCount_eq {n : ℕ} (P : Matrix n) (mask : ℕ) (e : Fin n) :
    maxCount P mask e = (maxB P (insert e (maskSet n mask))).card := by
  unfold maxCount
  rw [countFin_eq]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, allFin_iff, Bool.or_eq_true,
    Bool.not_eq_true', maxB, mem_insert, maskSet, beq_iff_eq]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1.symm,?_⟩
    intro u hu
    rcases h2 u with hh|hh
    · have : (mask.testBit u.val || u == e) = true := by
        rcases hu with h|h
        · simp [h]
        · simp [h]
      simp [this] at hh
    · simpa using hh
  · rintro ⟨h1,h2⟩
    refine ⟨h1.symm,?_⟩
    intro u
    cases h : (mask.testBit u.val || u == e)
    · exact Or.inl rfl
    · exact Or.inr (h2 u (by simpa [Bool.or_eq_true,or_comm] using h))

def fastKeyCheck {n : ℕ} (P : Matrix n) (k b mask : ℕ) (e : Fin n) : Bool :=
  isPoset P && decide (k < n) && decide (countFin n (fun i => mask.testBit i.val) = k) &&
  allFin n (fun i => allFin n (fun j => !(P i j && mask.testBit j.val) || mask.testBit i.val)) &&
  !mask.testBit e.val && allFin n (fun i => mask.testBit i.val || !P i e) &&
  decide (b < maxCount P mask e - 1 + (minCount P mask - 1))

theorem fastKeyCheck_sound {n : ℕ} {P : Matrix n} {k b mask : ℕ} {e : Fin n}
    (h : fastKeyCheck P k b mask e = true) : Hard P k b := by
  simp only [fastKeyCheck, Bool.and_eq_true, decide_eq_true_eq, allFin_iff, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hP,hk⟩,hc⟩,hd⟩,he⟩,hm⟩,hb⟩ := h
  obtain ⟨hi,ht⟩ := isPoset_sound hP
  apply keyWitnessCheck_sound (mask:=mask) (e:=e)
  apply decide_eq_true
  refine ⟨hi,ht,hk,?_,?_,?_,?_⟩
  · simpa [maskSet, countFin_eq] using hc
  · intro i j hij hj
    have hhh := hd i j
    have hj' : mask.testBit j.val = true := by simpa [maskSet] using hj
    simpa [hij,hj',maskSet] using hhh
  · simp only [minB, mem_filter, mem_compl, maskSet, mem_univ, true_and]
    refine ⟨by simpa using he,?_⟩
    intro i hs
    have hh := hm i
    have hf : mask.testBit i.val = false := by simpa using hs
    simpa [hf] using hh
  · simpa only [maxCount_eq, minCount_eq] using hb

#print axioms fastKeyCheck_sound
end SelectionProjection.Certificate
