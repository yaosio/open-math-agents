import WordFusedRef
namespace SelectionProjection.Certificate

/-- Parallel exchange of disjoint pairs of bits at a fixed displacement. -/
def swapMasked (w mask d : ℕ) : ℕ :=
  let t := ((w >>> d) ^^^ w) &&& mask
  w ^^^ t ^^^ (t <<< d)

theorem swapMasked_bit (w mask d i : ℕ)
    (hdisj : ¬(mask.testBit i=true ∧ (mask<<<d).testBit i=true)) :
    (swapMasked w mask d).testBit i =
      if mask.testBit i then w.testBit (d+i)
      else if (mask<<<d).testBit i then w.testBit (i-d) else w.testBit i := by
  unfold swapMasked
  simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  cases h : mask.testBit i
  · simp only [h,Bool.false_and,Bool.and_false,Bool.xor_false,if_false]
    by_cases hd:d≤i
    · simp only [hd,decide_true,Bool.true_and]
      have hi:d+(i-d)=i := by omega
      rw [hi]
      cases hw:mask.testBit (i-d) <;> cases a:w.testBit i <;> cases b:w.testBit (i-d) <;> simp [hw,a,b]
    · simp [hd]
  · have hh : (mask<<<d).testBit i=false := by
      cases he:(mask<<<d).testBit i
      · rfl
      · exact False.elim (hdisj ⟨h,he⟩)
    by_cases hd:d≤i
    · have h0 : mask.testBit (i-d)=false := by simpa [Nat.testBit_shiftLeft,hd] using hh
      simp only [h,h0,hd,decide_true,Bool.true_and,Bool.and_true,Bool.and_false,Bool.xor_false,if_true]
      cases w.testBit i <;> cases w.testBit (d+i) <;> rfl
    · simp only [h,hd,decide_false,Bool.false_and,Bool.and_true,Bool.xor_false,if_true]
      cases w.testBit i <;> cases w.testBit (d+i) <;> rfl

def rowMask16 (a : ℕ) : ℕ := 65535 <<< (16*a)
def colBase16 : ℕ := 0x0001000100010001000100010001000100010001000100010001000100010001
def colMask16 (a : ℕ) : ℕ := colBase16 <<< a

-- Small fixed mask identities, checked once independently of the
-- potentially millions of relation-inclusion checks.
theorem rowMask16_bit (a i j : Fin 16) :
    (rowMask16 a.val).testBit (16*i.val+j.val)=decide (i=a) := by
  revert a i j
  decide +kernel

theorem colMask16_bit (a i j : Fin 16) :
    (colMask16 a.val).testBit (16*i.val+j.val)=decide (j=a) := by
  revert a i j
  decide +kernel

#print axioms swapMasked_bit
#print axioms rowMask16_bit
#print axioms colMask16_bit
end SelectionProjection.Certificate
