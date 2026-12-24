import WordSwap
namespace SelectionProjection.Certificate

def swapRowsSorted (w : ℕ) (a b : Fin 16) : ℕ :=
  swapMasked w (rowMask16 a.val) (16*(b.val-a.val))
def swapColsSorted (w : ℕ) (a b : Fin 16) : ℕ :=
  swapMasked w (colMask16 a.val) (b.val-a.val)
def swapMatrixSorted (w : ℕ) (a b : Fin 16) : ℕ :=
  swapRowsSorted (swapColsSorted w a b) a b

theorem swapRowsSorted_bit (w : ℕ) (a b i j : Fin 16) (hab : a<b) :
    wordMatrix 16 (swapRowsSorted w a b) i j =
      wordMatrix 16 w (Equiv.swap a b i) j := by
  have hval:a.val<b.val:=hab
  have he : rowMask16 a.val <<< (16*(b.val-a.val))=rowMask16 b.val := by
    unfold rowMask16
    rw [←Nat.shiftLeft_add]
    congr 1
    omega
  unfold wordMatrix swapRowsSorted
  rw [swapMasked_bit]
  · rw [he,rowMask16_bit,rowMask16_bit]
    by_cases hi:i=a
    · subst i
      simp only [decide_true,if_true,Equiv.swap_apply_left]
      congr 1
      omega
    · by_cases hj:i=b
      · subst i
        simp only [hi,decide_false,Bool.false_eq_true,if_false,decide_true,if_true,Equiv.swap_apply_right]
        congr 1
        omega
      · simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  · rw [he,rowMask16_bit,rowMask16_bit]
    simp only [decide_eq_true_eq]
    intro ⟨hi,hj⟩
    exact (ne_of_lt hab) (hi.symm.trans hj)

theorem swapColsSorted_bit (w : ℕ) (a b i j : Fin 16) (hab : a<b) :
    wordMatrix 16 (swapColsSorted w a b) i j =
      wordMatrix 16 w i (Equiv.swap a b j) := by
  have hval:a.val<b.val:=hab
  have he : colMask16 a.val <<< (b.val-a.val)=colMask16 b.val := by
    unfold colMask16
    rw [←Nat.shiftLeft_add]
    congr 1
    omega
  unfold wordMatrix swapColsSorted
  rw [swapMasked_bit]
  · rw [he,colMask16_bit,colMask16_bit]
    by_cases hi:j=a
    · subst j
      simp only [decide_true,if_true,Equiv.swap_apply_left]
      congr 1
      omega
    · by_cases hj:j=b
      · subst j
        simp only [hi,decide_false,Bool.false_eq_true,if_false,decide_true,if_true,Equiv.swap_apply_right]
        congr 1
        omega
      · simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  · rw [he,colMask16_bit,colMask16_bit]
    simp only [decide_eq_true_eq]
    intro ⟨hi,hj⟩
    exact (ne_of_lt hab) (hi.symm.trans hj)

theorem swapMatrixSorted_bit (w : ℕ) (a b i j : Fin 16) (hab : a<b) :
    wordMatrix 16 (swapMatrixSorted w a b) i j =
      wordMatrix 16 w (Equiv.swap a b i) (Equiv.swap a b j) := by
  rw [swapMatrixSorted,swapRowsSorted_bit _ _ _ _ _ hab,swapColsSorted_bit _ _ _ _ _ hab]

def permuteWord (w : ℕ) : List (Fin 16 × Fin 16) → ℕ
  | [] => w
  | (a,b)::xs => swapMatrixSorted (permuteWord w xs) a b

def wordPerm : List (Fin 16 × Fin 16) → Equiv.Perm (Fin 16)
  | [] => Equiv.refl _
  | (a,b)::xs => (Equiv.swap a b).trans (wordPerm xs)

theorem permuteWord_bit (w : ℕ) (xs : List (Fin 16 × Fin 16))
    (h : ∀ p∈xs,p.1<p.2) (i j : Fin 16) :
    wordMatrix 16 (permuteWord w xs) i j =
      wordMatrix 16 w (wordPerm xs i) (wordPerm xs j) := by
  induction xs generalizing i j with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    rw [permuteWord,swapMatrixSorted_bit _ _ _ _ _ (h _ List.mem_cons_self),
      ih (fun p hp=>h p (List.mem_cons_of_mem _ hp))]
    rfl

#print axioms swapMatrixSorted_bit
#print axioms permuteWord_bit
end SelectionProjection.Certificate
