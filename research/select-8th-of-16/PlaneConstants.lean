import PlaneScalar
namespace SelectionProjection.Certificate.WideGeneral

def planeConst (width n x:ℕ):ℕ :=
  packLaneList width ((List.range n).map fun i=>if x.testBit i then planeFullMask width else 0)

theorem planeConst_extract {width n x l:ℕ} (hl:l<width) (hx:x<2^n):
    planeWord (planeConst width n x) width l n=x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i<n
  · let f:=fun i:ℕ=>if x.testBit i then planeFullMask width else 0
    have hL:((List.range n).map f)[i]?=some (f i):=by simp [hi]
    have h:=congrArg (fun v:ℕ=>v.testBit l) (packLaneList_at (width:=width) hL)
    change (laneSlice (planeConst width n x) width i).testBit l=_ at h
    rw [laneSlice_bit,Nat.testBit_and,Nat.testBit_two_pow_sub_one] at h
    simp only [hl,decide_true,Bool.and_true] at h
    rw [planeWord_bit,h]
    unfold f
    cases e:x.testBit i <;> simp [e,hi,planeFullMask,Nat.shiftLeft_eq,hl,Nat.testBit_two_pow_sub_one]
  · have hf:=Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n≤i)))
    simp [planeWord_bit,hi,hf]

/-- Produce the active-key mask from the actual five-bit size field. -/
def planeRange16 (N width:ℕ):ℕ :=
  packLaneList width ((List.range 16).map fun i=>planeLT (planeConst width 5 i) N width 5)

theorem planeRange16_extract {N width l:ℕ} (hl:l<width)
    (hn:planeWord N width l 5≤16):
    planeWord (planeRange16 N width) width l 16=2^(planeWord N width l 5)-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i<16
  · let f:=fun i:ℕ=>planeLT (planeConst width 5 i) N width 5
    have hL:((List.range 16).map f)[i]?=some (f i):=by simp [hi]
    have h:=congrArg (fun v:ℕ=>v.testBit l) (packLaneList_at (width:=width) hL)
    change (laneSlice (planeRange16 N width) width i).testBit l=_ at h
    rw [laneSlice_bit,Nat.testBit_and,Nat.testBit_two_pow_sub_one] at h
    simp only [hl,decide_true,Bool.and_true] at h
    rw [planeWord_bit,h,Nat.testBit_two_pow_sub_one]
    unfold f
    rw [planeLT_bit hl,planeConst_extract hl (by omega : i<2^5)]
    simp [hi]
  · have h0:¬i<planeWord N width l 5:=by omega
    simp [planeWord_bit,hi,Nat.testBit_two_pow_sub_one,h0]

def planeAscendingMask (width:ℕ):ℕ :=
  packLaneList width ((List.range 256).map fun p=>if p/16<p%16 then planeFullMask width else 0)

theorem planeAscendingMask_bit {width l:ℕ} (hl:l<width) (i j:Fin 16):
    (planeAscendingMask width).testBit (width*(16*i.val+j.val)+l)=decide (i<j) := by
  let p:=16*i.val+j.val
  have hp:p<256:=by dsimp [p];have:=i.isLt;have:=j.isLt;omega
  let f:=fun p:ℕ=>if p/16<p%16 then planeFullMask width else 0
  have hL:((List.range 256).map f)[p]?=some (f p):=by simp [hp]
  have h:=congrArg (fun v:ℕ=>v.testBit l) (packLaneList_at (width:=width) hL)
  change (laneSlice (planeAscendingMask width) width p).testBit l=_ at h
  rw [laneSlice_bit,Nat.testBit_and,Nat.testBit_two_pow_sub_one] at h
  simp only [hl,decide_true,Bool.and_true] at h
  change (planeAscendingMask width).testBit (width*p+l)=decide (i.val<j.val)
  rw [h]
  have h1:p/16=i.val:=by dsimp [p];omega
  have h2:p%16=j.val:=by dsimp [p];omega
  unfold f
  rw [h1,h2]
  by_cases h:i.val<j.val <;> simp [h,planeFullMask,Nat.shiftLeft_eq,hl,Nat.testBit_two_pow_sub_one]

#print axioms planeRange16_extract
#print axioms planeAscendingMask_bit
end SelectionProjection.Certificate.WideGeneral
