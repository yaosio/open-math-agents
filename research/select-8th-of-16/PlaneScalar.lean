import PlaneGatherTable
namespace SelectionProjection.Certificate.WideGeneral

/-- Low bitplanes to a Nat record, with the next coordinate added
arithmetically (there is no carry from the lower coordinates). -/
theorem planeWord_succ_add (W width l n:ℕ):
    planeWord W width l (n+1)=planeWord W width l n+
      if W.testBit (width*n+l) then 2^n else 0 := by
  rw [planeWord]
  cases h:W.testBit (width*n+l) with
  |false=>simp
  |true=>
    rw [if_pos rfl,Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.or_two_pow_eq_add_of_lt (planeWord_bound W width l n)

def planeFullMask (width:ℕ):ℕ := (1<<<width)-1

/-- Compare all lane-wise n-bit integers simultaneously. False lanes
outside the width are irrelevant. -/
def planeLT (A B width:ℕ):ℕ→ℕ
  | 0 => 0
  | n+1 => 
    let a:=laneSlice A width n
    let b:=laneSlice B width n
    let f:=planeFullMask width
    ((a^^^f)&&&b)|||(((a^^^b)^^^f)&&&planeLT A B width n)

theorem planeLT_bit {A B width l:ℕ} (hl:l<width) (n:ℕ):
    (planeLT A B width n).testBit l =
      decide (planeWord A width l n < planeWord B width l n) := by
  induction n with
  |zero=>simp [planeLT,planeWord]
  |succ n ih=>
    simp only [planeLT,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
      laneSlice_bit,hl,decide_true,Bool.and_true,planeFullMask,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow_sub_one,ih,planeWord_succ_add]
    have ha:=planeWord_bound A width l n
    have hb:=planeWord_bound B width l n
    cases xa:A.testBit (width*n+l) <;> cases xb:B.testBit (width*n+l)
    · simp
    · have h:planeWord A width l n < planeWord B width l n+2^n:=by omega
      simp [h]
    · have h:¬planeWord A width l n+2^n < planeWord B width l n:=by omega
      simp [h]
    · simp

def planeLessAllCheck (A B width n mask:ℕ):Bool :=
  decide (mask&&&planeLT A B width n=mask)

theorem planeLessAllCheck_sound {A B width n mask l:ℕ}
    (hl:l<width) (hm:mask.testBit l=true)
    (h:planeLessAllCheck A B width n mask=true):
    planeWord A width l n<planeWord B width l n := by
  simp only [planeLessAllCheck,decide_eq_true_eq] at h
  have hh:=(and_eq_left_iff_bits _ _).mp h _ hm
  rw [planeLT_bit hl,decide_eq_true_eq] at hh
  exact hh

#print axioms planeLessAllCheck_sound
end SelectionProjection.Certificate.WideGeneral
