import RepeatWord
namespace SelectionProjection.Certificate

theorem laneSlice_mod (a w i : ℕ) :
    laneSlice a w i = (a / 2^(w*i)) % 2^w := by
  simp only [laneSlice,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod]

theorem laneSlice_zero (a w : ℕ) : laneSlice a w 0=a%2^w := by
  simp [laneSlice_mod]

theorem laneSlice_succ (a w i : ℕ) :
    laneSlice a w (i+1)=laneSlice (a/2^w) w i := by
  simp only [laneSlice_mod,Nat.mul_succ,Nat.pow_add,Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm (2^ (w*i))]

/-- Independent radix lanes do not carry when each lane addition fits. -/
theorem laneSlice_add_of_bound (w i a b : ℕ)
    (h : ∀ j≤i,laneSlice a w j+laneSlice b w j<2^w) :
    laneSlice (a+b) w i=laneSlice a w i+laneSlice b w i := by
  induction i generalizing a b with
  | zero =>
    have h0:=h 0 (by omega)
    simp only [laneSlice_zero] at h0 ⊢
    rw [Nat.add_mod,Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0:=h 0 (by omega)
    simp only [laneSlice_zero] at h0
    have he:(a+b)/2^w=a/2^w+b/2^w := by
      rw [Nat.add_div (Nat.two_pow_pos _)]
      simp [Nat.not_le.mpr h0]
    simp only [laneSlice_succ,he]
    apply ih
    intro j hj
    rw [←laneSlice_succ,←laneSlice_succ]
    exact h (j+1) (by omega)

/-- All lanes at once: the low seven bits are the only allowed input
bits. Addition therefore cannot carry into the next byte. -/
def wideAdd8Check (k A B C : ℕ) : Bool :=
  let M:=repeatWord 127 8 k
  decide (A&&&M=A ∧ B&&&M=B ∧ A+B=C)

theorem wideAdd8Check_sound {k A B C i : ℕ} (hi:i<2^k)
    (h:wideAdd8Check k A B C=true) :
    laneSlice A 8 i+laneSlice B 8 i=laneSlice C 8 i := by
  simp only [wideAdd8Check,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hc⟩:=h
  have small {V:ℕ} (hv:V&&&repeatWord 127 8 k=V) (j:ℕ) (hj:j≤i) :
      laneSlice V 8 j < 128 := by
    have hh:=lane_and_inclusion (width:=8) (l:=j) hv
    rw [repeatWord_slice (by decide : (127:ℕ)<2^8) (hj.trans_lt hi)] at hh
    have ht : laneSlice V 8 j &&& 127 < 2^7 := Nat.and_lt_two_pow _ (by decide)
    rw [hh] at ht
    exact ht
  rw [←hc,laneSlice_add_of_bound]
  intro j hj
  have h1:=small ha j hj
  have h2:=small hb j hj
  norm_num
  omega

/-- Equality verifies a whole lane table in one integer comparison. -/
theorem wideEq_lane {w A B i : ℕ} (h:A=B) :
    laneSlice A w i=laneSlice B w i := by rw [h]

#print axioms wideAdd8Check_sound
end SelectionProjection.Certificate
