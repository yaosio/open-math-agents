import SwapLanes
namespace SelectionProjection.Certificate

/-- Repeat a fixed-width constant in 2^k lanes using k doublings. -/
def repeatWord (w width : ℕ) : ℕ→ℕ
  | 0=>w
  | k+1 =>
    let a := repeatWord w width k
    a ||| (a<<<(width*2^k))

theorem repeatWord_bit {w width : ℕ} (hb : w<2^width) (k i : ℕ) :
    (repeatWord w width k).testBit i=
      (decide (i<width*2^k) && w.testBit (i%width)) := by
  induction k generalizing i with
  | zero =>
    simp only [repeatWord,Nat.pow_zero,Nat.mul_one]
    by_cases hi:i<width
    · simp [hi,Nat.mod_eq_of_lt hi]
    · have hge:width≤i:=by omega
      simp [hi,Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) hge))]
  | succ k ih =>
    rw [repeatWord,Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih]
    have he : width*2^(k+1)=width*2^k+width*2^k := by rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]
    rw [he]
    by_cases hi:i<width*2^k
    · have h1 : ¬width*2^k≤i := by omega
      have h2 : i<width*2^k+width*2^k := by omega
      simp [hi,h1,h2]
    · have h1 : width*2^k≤i:=by omega
      have hmod : (i-width*2^k)%width=i%width := by
        have hh : i=width*2^k+(i-width*2^k):=by omega
        conv_rhs => rw [hh,Nat.add_mod]
        simp
      have h2 : i-width*2^k<width*2^k ↔ i<width*2^k+width*2^k := by omega
      simp [hi,h1,hmod,h2]

theorem repeatWord_slice {w width k l : ℕ} (hb:w<2^width) (hl:l<2^k) :
    laneSlice (repeatWord w width k) width l=w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [laneSlice_bit,repeatWord_bit hb]
  by_cases hi:i<width
  · have he : width*l+i<width*2^k := by
      have h1 : width*l+width≤width*2^k := by
        rw [←Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hm : (width*l+i)%width=i := by
      rw [Nat.add_mod]
      simp [Nat.mod_eq_of_lt hi]
    simp [hi,he,hm]
  · have hz : w.testBit i=false :=
      Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi,hz,Bool.and_false]

theorem laneSlice_and (a b width l : ℕ) :
    laneSlice (a&&&b) width l=laneSlice a width l &&& laneSlice b width l := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [laneSlice_bit,Nat.testBit_and]
  cases decide (i<width) <;> simp

theorem laneSlice_or (a b width l : ℕ) :
    laneSlice (a|||b) width l=laneSlice a width l ||| laneSlice b width l := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [laneSlice_bit,Nat.testBit_or]
  cases decide (i<width) <;> simp

def laneShiftMask (width d : ℕ) : ℕ :=
  ((2^width-1)<<<d) &&& (2^width-1)

theorem laneShiftMask_bit (width d i : ℕ) :
    (laneShiftMask width d).testBit i=(decide (d≤i) && decide (i<width)) := by
  simp only [laneShiftMask,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases hi:i<width
  · have hf:i-d<width := by omega
    simp [hi,hf]
  · simp [hi,Bool.and_false]

def wideShiftLeft (w width k d : ℕ) : ℕ :=
  (w<<<d) &&& repeatWord (laneShiftMask width d) width k

theorem wideShiftLeft_bit {w width k d l i : ℕ} (hl:l<2^k) (hi:i<width) :
    (wideShiftLeft w width k d).testBit (width*l+i)=
      (decide (d≤i) && w.testBit (width*l+(i-d))) := by
  have hb : laneShiftMask width d<2^width := by
    apply Nat.and_lt_two_pow
    have hp:=Nat.two_pow_pos width
    omega
  have hmask := congrArg (fun x:ℕ=>x.testBit i) (repeatWord_slice hb hl)
  rw [laneSlice_bit,laneShiftMask_bit] at hmask
  simp only [hi,decide_true,Bool.and_true] at hmask
  rw [wideShiftLeft,Nat.testBit_and,Nat.testBit_shiftLeft,hmask]
  by_cases hd:d≤i
  · have hdi : d≤width*l+i := by omega
    have he : width*l+i-d=width*l+(i-d) := by omega
    simp [hd,hdi,he]
  · simp [hd,Bool.and_false]

#print axioms repeatWord_slice
#print axioms wideShiftLeft_bit
end SelectionProjection.Certificate
