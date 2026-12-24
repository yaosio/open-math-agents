import WordSwap
namespace SelectionProjection.Certificate

def laneSlice (w width l : ℕ) : ℕ := (w >>> (width*l)) &&& (2^width-1)

theorem laneSlice_bit (w width l i : ℕ) :
    (laneSlice w width l).testBit i=(w.testBit (width*l+i) && decide (i<width)) := by
  simp [laneSlice,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Bool.and_comm]

theorem laneSlice_bound (w width l : ℕ) : laneSlice w width l<2^width:=by
  apply Nat.and_lt_two_pow
  have hp : 0<(2:ℕ)^width := Nat.two_pow_pos _
  omega

/-- One wide bit-pair exchange can be certified separately for every
lane. Checked low/high mask slices and a bound on the local shifted mask
exclude any cross-lane effect. -/
theorem swapMasked_lane {w M L d width l : ℕ}
    (hG : M &&& (M<<<d)=0)
    (hL : L &&& (L<<<d)=0)
    (hbound : L<<<d<2^width)
    (hmask : laneSlice M width l=L)
    (hhigh : laneSlice (M<<<d) width l=L<<<d) :
    laneSlice (swapMasked w M d) width l =
      swapMasked (laneSlice w width l) L d := by
  have hLb : L<2^width := by
    rw [Nat.shiftLeft_eq] at hbound
    exact (Nat.le_mul_of_pos_right L (Nat.two_pow_pos d)).trans_lt hbound
  have sg : ∀ i, ¬(M.testBit i=true ∧ (M<<<d).testBit i=true) := by
    intro i ⟨ha,hb⟩
    have hh:=(and_eq_zero_iff_bits _ _).mp hG i ha
    rw [hh] at hb
    contradiction
  have sl : ∀ i, ¬(L.testBit i=true ∧ (L<<<d).testBit i=true) := by
    intro i ⟨ha,hb⟩
    have hh:=(and_eq_zero_iff_bits _ _).mp hL i ha
    rw [hh] at hb
    contradiction
  apply Nat.eq_of_testBit_eq
  intro i
  rw [laneSlice_bit,swapMasked_bit _ _ _ _ (sg _),swapMasked_bit _ _ _ _ (sl _)]
  by_cases hi:i<width
  · have hm:=congrArg (fun x:ℕ=>x.testBit i) hmask
    have hh:=congrArg (fun x:ℕ=>x.testBit i) hhigh
    rw [laneSlice_bit] at hm hh
    simp only [hi,decide_true,Bool.and_true] at hm hh ⊢
    rw [hm,hh]
    cases ha:L.testBit i
    · cases hb:(L<<<d).testBit i
      · simp [ha,hb,laneSlice_bit,hi]
      · have hb' := hb
        simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hb'
        have he : width*l+i-d=width*l+(i-d) := by omega
        have ht : i-d<width := by omega
        simp [ha,hb,laneSlice_bit,he,ht]
    · have hw : (L<<<d).testBit (d+i)=true := by
        rw [Nat.testBit_shiftLeft]
        simp [show d≤d+i by omega,show d+i-d=i by omega,ha]
      have ht : d+i<width := by
        by_contra! hz
        have hh : (L<<<d).testBit (d+i)=false :=
          Nat.testBit_lt_two_pow (hbound.trans_le (Nat.pow_le_pow_right (by decide) hz))
        rw [hh] at hw
        contradiction
      have he : d+(width*l+i)=width*l+(d+i) := by omega
      simp [ha,laneSlice_bit,ht,he]
  · have hz : width≤i := by omega
    have h1 : L.testBit i=false :=
      Nat.testBit_lt_two_pow (hLb.trans_le (Nat.pow_le_pow_right (by decide) hz))
    have h2 : (L<<<d).testBit i=false :=
      Nat.testBit_lt_two_pow (hbound.trans_le (Nat.pow_le_pow_right (by decide) hz))
    simp [hi,h1,h2,laneSlice_bit]

/-- Many independent inclusion checks are certified by one packed AND. -/
theorem lane_and_inclusion {a b width l : ℕ} (h:a &&& b=a) :
    laneSlice a width l &&& laneSlice b width l=laneSlice a width l := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hh:=congrArg (fun x:ℕ=>x.testBit (width*l+i)) h
  simp only [Nat.testBit_and] at hh
  simp only [Nat.testBit_and,laneSlice_bit]
  cases hd:decide (i<width) <;> simp [hd,hh]

#print axioms swapMasked_lane
#print axioms lane_and_inclusion
end SelectionProjection.Certificate
