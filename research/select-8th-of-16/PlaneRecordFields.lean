import PlaneGatherTable
import PlaneFusedZero
namespace SelectionProjection.Certificate.WideGeneral

/-- Exact low fields of an identity-tagged record. The high ID cannot
alter the underlying packed claim. -/
theorem record_field {T:PackedClaimTable} {i off n:ℕ} (h:off+n≤288):
    laneSlice (T.record i>>>off) n 0=laneSlice (T.raw i>>>off) n 0 := by
  apply Nat.eq_of_testBit_eq
  intro p
  simp only [laneSlice_bit,Nat.mul_zero,Nat.zero_add,Nat.testBit_shiftRight]
  by_cases hp:p<n
  · simp only [hp,decide_true,Bool.and_true]
    have hh:=congrArg (fun v:ℕ=>v.testBit (off+p)) (T.record_raw i)
    rw [Nat.testBit_mod_two_pow] at hh
    simpa [show off+p<288 by omega] using hh
  · simp [hp]

theorem planeField_record {T:PackedClaimTable} {C width l id off n:ℕ}
    (h:planeWord C width l 512=T.record id) (hfield:off+n≤288):
    planeWord (C>>>(width*off)) width l n=laneSlice (T.raw id>>>off) n 0 := by
  rw [planeWord_field_crop (total:=512) (by omega),h,record_field hfield]

theorem planeField_id {T:PackedClaimTable} {C width l id:ℕ}
    (h:planeWord C width l 512=T.record id) (hi:id<2^32):
    planeWord (C>>>(width*288)) width l 32=id := by
  rw [planeWord_field_crop (total:=512) (by decide),h,laneSlice_zero,Nat.shiftRight_eq_div_pow,T.record_id,Nat.mod_eq_of_lt hi]

theorem planeField_word {T:PackedClaimTable} {C width l id:ℕ}
    (h:planeWord C width l 512=T.record id):
    planeWord C width l 256=(T.claim id).word := by
  have hh:=planeField_record (off:=0) (n:=256) h (by decide)
  simpa [PackedClaimTable.claim] using hh

theorem planeField_size {T:PackedClaimTable} {C width l id:ℕ}
    (h:planeWord C width l 512=T.record id):
    planeWord (C>>>(width*256)) width l 8=(T.claim id).n := by
  have hh:=planeField_record (off:=256) (n:=8) h (by decide)
  simpa [PackedClaimTable.claim,laneSlice_mod,Nat.shiftRight_eq_div_pow] using hh

theorem planeField_rank {T:PackedClaimTable} {C width l id:ℕ}
    (h:planeWord C width l 512=T.record id):
    planeWord (C>>>(width*264)) width l 8=(T.claim id).k := by
  have hh:=planeField_record (off:=264) (n:=8) h (by decide)
  simpa [PackedClaimTable.claim,laneSlice_mod,Nat.shiftRight_eq_div_pow] using hh

theorem planeField_budget {T:PackedClaimTable} {C width l id:ℕ}
    (h:planeWord C width l 512=T.record id):
    planeWord (C>>>(width*272)) width l 8=(T.claim id).b := by
  have hh:=planeField_record (off:=272) (n:=8) h (by decide)
  simpa [PackedClaimTable.claim,laneSlice_mod,Nat.shiftRight_eq_div_pow] using hh

/-- One packed comparison establishes chronological legitimacy of all
reference IDs. The IDs are part of actual gathered table records. -/
theorem planeEarlier_record {T:PackedClaimTable} {P Q width l pid qid:ℕ}
    (hl:l<width)
    (hp:planeWord P width l 512=T.record pid)
    (hq:planeWord Q width l 512=T.record qid)
    (hpid:pid<2^32) (hqid:qid<2^32)
    (h:planeLessAllCheck (Q>>>(width*288)) (P>>>(width*288)) width 32
      (planeFullMask width)=true):qid<pid := by
  have hh:=planeLessAllCheck_sound hl
    (by simp [planeFullMask,Nat.shiftLeft_eq,hl,Nat.testBit_two_pow_sub_one]) h
  rw [planeField_id hq hqid,planeField_id hp hpid] at hh
  exact hh

/-- A narrow scalar field is sound when the actual linked value fits. -/
theorem planeField_narrow {C width l n m v:ℕ}
    (h:planeWord C width l n=v) (hs:v<2^m) (hm:m≤n):
    planeWord C width l m=v := by
  rw [←h] at hs
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb:b<m
  · rw [←h]
    simp [planeWord_bit,hb,show b<n by omega]
  · have hf:(planeWord C width l n).testBit b=false:=
      Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h] at hf
    simp [planeWord_bit,hb,hf]

#print axioms planeEarlier_record
#print axioms planeField_narrow
#print axioms planeField_id
#print axioms planeField_budget
end SelectionProjection.Certificate.WideGeneral
