import WordPermute
namespace SelectionProjection.Certificate

def rectWordList (S T : ℕ) : List (Fin 16) → ℕ
  | [] => 0
  | x::xs => if S.testBit x.val then
      (((T &&& 65535) <<< (16*x.val)) ||| rectWordList S T xs)
    else rectWordList S T xs

def rectWord (S T : ℕ) : ℕ := rectWordList S T (List.finRange 16)

theorem rowPart_bit (T : ℕ) (x i j : Fin 16) :
    (((T &&& 65535) <<< (16*x.val))).testBit (16*i.val+j.val) =
      (decide (x=i) && T.testBit j.val) := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_and]
  have hj : j.val<16 := j.isLt
  by_cases h:x=i
  · subst x
    have he : 16*i.val+j.val-16*i.val=j.val := by omega
    have hi : 16*i.val≤16*i.val+j.val := by omega
    rw [he]
    have hh : ∀ a : Fin 16,(65535:ℕ).testBit a.val=true := by decide +kernel
    simp [hi,hh j]
  · by_cases hlt:i<x
    · have hv : i.val<x.val:=hlt
      have he : ¬16*x.val≤16*i.val+j.val := by omega
      simp [h,he]
    · have hv : x.val<i.val := by
        have hn : x.val≠i.val := fun he=>h (Fin.ext he)
        have ht : ¬i.val<x.val := hlt
        omega
      have he : 16≤16*i.val+j.val-16*x.val := by omega
      have hf : 65535 < 2^(16*i.val+j.val-16*x.val) :=
        (show 65535<2^16 by decide).trans_le (Nat.pow_le_pow_right (by decide) he)
      simp [h,Nat.testBit_lt_two_pow hf,Bool.and_false]

theorem rectWordList_bit (S T : ℕ) (xs : List (Fin 16)) (i j : Fin 16) :
    (rectWordList S T xs).testBit (16*i.val+j.val) =
      (decide (i∈xs) && S.testBit i.val && T.testBit j.val) := by
  induction xs with
  | nil => simp [rectWordList]
  | cons x xs ih =>
    rw [rectWordList]
    cases hs : S.testBit x.val
    · simp only [hs,Bool.false_eq_true,if_false]
      rw [ih]
      by_cases h:x=i
      · subst x
        simp [hs]
      · simp [Ne.symm h]
    · simp only [hs,if_true]
      rw [Nat.testBit_or,rowPart_bit,ih]
      by_cases h:x=i
      · subst x
        simp [hs]
      · simp [h,Ne.symm h]

theorem rectWord_bit (S T : ℕ) (i j : Fin 16) :
    (rectWord S T).testBit (16*i.val+j.val) = (S.testBit i.val && T.testBit j.val) := by
  rw [rectWord,rectWordList_bit]
  simp

#print axioms rectWord_bit
end SelectionProjection.Certificate
