import PlaneVertex
namespace SelectionProjection.Certificate.WideGeneral

/-- The record at lane l is obtained by taking one bit from every plane.
This function is used in the semantic theorem, not the bulk checker. -/
def planeWord (W width l:ℕ) : ℕ→ℕ
  | 0 => 0
  | n+1 => planeWord W width l n ||| (if W.testBit (width*n+l) then 1<<<n else 0)

theorem planeWord_bit (W width l n i:ℕ) :
    (planeWord W width l n).testBit i=
      (decide (i<n) && W.testBit (width*i+l)) := by
  induction n with
  |zero=>simp [planeWord]
  |succ n ih=>
    simp only [planeWord,Nat.testBit_or,ih]
    by_cases h:i=n
    · subst i
      cases e:W.testBit (width*n+l) <;> simp [e,Nat.testBit_shiftLeft]
    · by_cases hi:i<n
      · have hn:¬n≤i:=by omega
        cases e:W.testBit (width*n+l) <;> simp [e,Nat.testBit_shiftLeft,hi,hn,show i<n+1 by omega]
      · have hn:n<i:=by omega
        have hfalse:(1:ℕ).testBit (i-n)=false:=by
          apply Nat.testBit_lt_two_pow
          exact Nat.pow_lt_pow_right (by decide) (by omega : 0<i-n)
        cases e:W.testBit (width*n+l) <;> simp [e,Nat.testBit_shiftLeft,hi,hn.le,hfalse,show ¬i<n+1 by omega]

theorem planeWord_bound (W width l n:ℕ) : planeWord W width l n<2^n := by
  by_contra! hh
  obtain ⟨i,hi,hb⟩:=Nat.exists_ge_and_testBit_of_ge_two_pow hh
  simp [planeWord_bit,not_lt.mpr hi] at hb

/-- Two plane tables agree in each extracted record if they are equal. -/
theorem planeWord_congr {W V width l n:ℕ} (h:W=V) :
    planeWord W width l n=planeWord V width l n := by rw [h]

theorem planeWord_shift_bit {S width l d i n:ℕ}
    (hl:l<width) (hi:i-d<n) :
    (planeWord S width l n<<<d).testBit i =
      (S<<<(d*width)).testBit (width*i+l) := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,planeWord_bit]
  by_cases hd:d≤i
  · have he:width*i+l-d*width=width*(i-d)+l:=by
      have hh:=Nat.mul_le_mul_left width hd
      rw [Nat.mul_sub_left_distrib,Nat.mul_comm d width]
      omega
    have hh:d*width≤width*i+l:=by
      rw [Nat.mul_comm d width]
      have :=Nat.mul_le_mul_left width hd
      omega
    simp [hd,hi,hh,he]
  · have hh:¬d*width≤width*i+l:=by
      have h:=Nat.mul_le_mul_left width (show i+1≤d by omega)
      rw [Nat.mul_succ] at h
      rw [Nat.mul_comm d width]
      omega
    simp [hd,hh]

theorem planeVertexValid_local {width l d S:ℕ} (hl:l<width)
    (h:planeVertexValid width (d,S)=true) :
    stageValid (planeWord S width l 16) d := by
  simp only [planeVertexValid,decide_eq_true_eq] at h
  obtain ⟨hd,hd16,hdisj,hb⟩:=h
  refine ⟨hd,hd16,?_,?_⟩
  · apply (and_eq_zero_iff_bits _ _).mpr
    intro i hi
    rw [planeWord_bit,Bool.and_eq_true,decide_eq_true_eq] at hi
    have hlocal: i-d<16:=by omega
    rw [planeWord_shift_bit hl hlocal]
    exact (and_eq_zero_iff_bits _ _).mp hdisj _ hi.2
  · change planeWord S width l 16<<<d<2^16
    by_contra! hn
    obtain ⟨i,hi,hbit⟩:=Nat.exists_ge_and_testBit_of_ge_two_pow hn
    have hh:i-d<16:=by
      rw [Nat.testBit_shiftLeft,planeWord_bit] at hbit
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hbit
      exact hbit.2.1
    rw [planeWord_shift_bit hl hh] at hbit
    have hx:16*width≤width*i+l:=by
      have h1:=Nat.mul_le_mul_left width hi
      rw [Nat.mul_comm width 16]at h1
      omega
    have hb':S<<<(d*width)<2^(16*width):=by simpa [Nat.shiftLeft_eq] using hb
    have hf:=Nat.testBit_lt_two_pow (hb'.trans_le (Nat.pow_le_pow_right (by decide) hx))
    rw [hbit] at hf
    contradiction

#print axioms planeVertexValid_local
end SelectionProjection.Certificate.WideGeneral
