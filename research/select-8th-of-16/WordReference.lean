import FastReference
import WordMasks
namespace SelectionProjection.Certificate

def rowImageList {n : ℕ} (P : Matrix n) (i : Fin n) (f : Fin n → Fin n) :
    List (Fin n) → ℕ
  | [] => 0
  | j::js =>
    let rest := rowImageList P i f js
    if P i j then rest ||| 2^(f j).val else rest

theorem rowImageList_has {n : ℕ} {P : Matrix n} {i j : Fin n}
    {f : Fin n → Fin n} {js : List (Fin n)}
    (hj : j ∈ js) (hP : P i j = true) :
    (rowImageList P i f js).testBit (f j).val = true := by
  induction js with
  | nil => simp at hj
  | cons x xs ih =>
    rw [rowImageList]
    rcases List.mem_cons.mp hj with rfl|hj'
    · simp [hP,Nat.testBit_or,Nat.testBit_two_pow]
    · have h := ih hj'
      split <;> simp [Nat.testBit_or,h]

def rowImage {n : ℕ} (P : Matrix n) (i : Fin n) (f : Fin n → Fin n) : ℕ :=
  rowImageList P i f (List.finRange n)

theorem rowImage_has {n : ℕ} {P : Matrix n} {i j : Fin n}
    {f : Fin n → Fin n} (h : P i j = true) :
    (rowImage P i f).testBit (f j).val = true :=
  rowImageList_has (by simp) h

def wordRenameCheck {n : ℕ} (P : Matrix n) (rows : Array ℕ)
    (f : Fin n → Fin n) : Bool :=
  allFin n (fun i => allFin n (fun j => !(f i == f j) || i == j)) &&
  allFin n (fun i =>
    let a := rowImage P i f
    decide (a &&& rows[(f i).val]! = a))

theorem wordRenameCheck_valid {n : ℕ} {P : Matrix n} {rows : Array ℕ}
    {f : Fin n → Fin n} (h : wordRenameCheck P rows f = true) :
    fastRenameCheck P (decode n rows) f = true := by
  simp only [wordRenameCheck,Bool.and_eq_true,allFin_iff,decide_eq_true_eq] at h
  simp only [fastRenameCheck,Bool.and_eq_true,allFin_iff]
  refine ⟨h.1,?_⟩
  intro i j
  cases hh : P i j
  · simp [hh]
  · have hw := (and_eq_left_iff_bits _ _).mp (h.2 i) (f j).val (rowImage_has hh)
    simpa only [hh,Bool.not_true,Bool.false_or,decode] using hw

def wordRefCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (ref : Reference n) : Bool :=
  match prior[ref.1]? with
  | none => false
  | some c => decide (c.n = n ∧ c.k = k ∧ b ≤ c.b) &&
      wordRenameCheck P c.rows ref.2

theorem wordRefCheck_sound {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (ref : Reference n) (hp : ∀ c, c ∈ prior → c.Sound)
    (h : wordRefCheck prior P k b ref = true) : Hard P k b := by
  apply fastRefCheck_sound prior P k b ref hp
  unfold wordRefCheck at h
  unfold fastRefCheck
  split at h
  · contradiction
  · rename_i c hc
    rw [hc]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1,wordRenameCheck_valid h.2⟩
#print axioms wordRefCheck_sound
end SelectionProjection.Certificate
