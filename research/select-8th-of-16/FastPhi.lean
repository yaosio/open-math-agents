import FastBool
import PhiWitness
namespace SelectionProjection.Certificate
open Finset

def downMaskCheck {n : ℕ} (P : Matrix n) (k mask : ℕ) : Bool :=
  decide (mask < 2^n) &&
  decide (countFin n (fun i => mask.testBit i.val) = k) &&
  allFin n (fun i => allFin n (fun j => !(P i j && mask.testBit j.val) || mask.testBit i.val))

theorem downMaskCheck_sound {n : ℕ} {P : Matrix n} {k mask : ℕ}
    (h : downMaskCheck P k mask = true) :
    mask < 2^n ∧ (maskSet n mask).card = k ∧
    ∀ u v, P u v = true → v ∈ maskSet n mask → u ∈ maskSet n mask := by
  simp only [downMaskCheck, Bool.and_eq_true, decide_eq_true_eq, allFin_iff] at h
  obtain ⟨⟨hm,hc⟩,hd⟩ := h
  refine ⟨hm,by simpa [countFin_eq,maskSet] using hc,?_⟩
  intro i j hij hj
  have hj' : mask.testBit j.val = true := by simpa [maskSet] using hj
  have hhh := hd i j
  simpa [hij,hj',maskSet] using hhh

def maxMaskCount {n : ℕ} (P : Matrix n) (mask : ℕ) : ℕ :=
  countFin n fun v => mask.testBit v.val &&
    allFin n (fun u => !mask.testBit u.val || !P v u)

theorem maxMaskCount_eq {n : ℕ} (P : Matrix n) (mask : ℕ) :
    maxMaskCount P mask = (maxB P (maskSet n mask)).card := by
  unfold maxMaskCount
  rw [countFin_eq]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, allFin_iff, Bool.or_eq_true,
    Bool.not_eq_true', maxB, maskSet]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    intro u hu
    rcases h2 u with hh|hh
    · simp [hu] at hh
    · exact hh
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    intro u
    cases h : mask.testBit u.val
    · exact Or.inl rfl
    · exact Or.inr (h2 u h)

def lowerMaskWeight {n : ℕ} (P : Matrix n) (mask : ℕ) : ℕ :=
  let b := minCount P mask - 1
  2^b - (b+1)

def upperMaskWeight {n : ℕ} (P : Matrix n) (mask : ℕ) : ℕ :=
  2^(maxMaskCount P mask-1)

theorem lowerMaskWeight_eq {n : ℕ} (P : Matrix n) (mask : ℕ) :
    lowerMaskWeight P mask = lowerWeight P (maskSet n mask) := by
  simp [lowerMaskWeight,lowerWeight,minCount_eq]

theorem upperMaskWeight_eq {n : ℕ} (P : Matrix n) (mask : ℕ) :
    upperMaskWeight P mask = upperWeight P (maskSet n mask) := by
  simp [upperMaskWeight,upperWeight,maxMaskCount_eq]

def increasingFrom (a : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => decide (a < x) && increasingFrom x xs

def increasing : List ℕ → Bool
  | [] => true
  | x::xs => increasingFrom x xs

theorem increasingFrom_sound {a : ℕ} {xs : List ℕ}
    (h : increasingFrom a xs = true) :
    (∀ x ∈ xs, a < x) ∧ xs.Nodup := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [increasingFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha,hn⟩ := ih h.2
    refine ⟨?_,List.nodup_cons.mpr ⟨fun hx => (lt_irrefl x) (ha x hx),hn⟩⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact h.1
    · exact h.1.trans (ha u hu)

theorem increasing_sound {xs : List ℕ} (h : increasing xs = true) : xs.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    obtain ⟨hh,hn⟩ := increasingFrom_sound h
    exact List.nodup_cons.mpr ⟨fun hx => (lt_irrefl x) (hh x hx),hn⟩

theorem sum_toFinset {xs : List ℕ} (h : xs.Nodup) (f : ℕ → ℕ) :
    (∑ a ∈ xs.toFinset, f a) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha), ih hn]
    rfl

def fastPhiCheck {n : ℕ} (P : Matrix n) (k b : ℕ) (lower upper : List ℕ) : Bool :=
  isPoset P && decide (k < n) &&
  increasing lower && increasing upper &&
  lower.all (downMaskCheck P k) && upper.all (downMaskCheck P (k+1)) &&
  decide (2^b < (lower.map (lowerMaskWeight P)).sum + (upper.map (upperMaskWeight P)).sum)

theorem fastPhiCheck_sound {n : ℕ} {P : Matrix n} {k b : ℕ}
    {lower upper : List ℕ} (h : fastPhiCheck P k b lower upper = true) :
    Hard P k b := by
  simp only [fastPhiCheck, Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hP,hk⟩,hL⟩,hU⟩,hl⟩,hu⟩,hv⟩ := h
  obtain ⟨hi,ht⟩ := isPoset_sound hP
  apply phiWitnessCheck_sound (lower:=lower.toFinset) (upper:=upper.toFinset)
  apply decide_eq_true
  refine ⟨hi,ht,hk,?_,?_,?_⟩
  · intro a ha
    exact downMaskCheck_sound (hl a (by simpa using ha))
  · intro a ha
    exact downMaskCheck_sound (hu a (by simpa using ha))
  · rw [sum_toFinset (increasing_sound hL),sum_toFinset (increasing_sound hU)]
    have h1 := funext (lowerMaskWeight_eq P)
    have h2 := funext (upperMaskWeight_eq P)
    rw [←h1,←h2]
    exact hv

#print axioms fastPhiCheck_sound
end SelectionProjection.Certificate
