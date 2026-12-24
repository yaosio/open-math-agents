import CompactClaimTable
namespace SelectionProjection.Certificate.WideGeneral

theorem compactRecord_field {T:CompactClaimTable} {i off n:ℕ} (h:off+n≤144):
    laneSlice (T.record i>>>off) n 0=laneSlice (T.raw i>>>off) n 0 := by
  apply Nat.eq_of_testBit_eq
  intro p
  simp only [laneSlice_bit,Nat.mul_zero,Nat.zero_add,Nat.testBit_shiftRight]
  by_cases hp:p<n
  · simp only [hp,decide_true,Bool.and_true]
    have hh:=congrArg (fun v:ℕ=>v.testBit (off+p)) (T.record_raw i)
    rw [Nat.testBit_mod_two_pow] at hh
    simpa [show off+p<144 by omega] using hh
  · simp [hp]

theorem upperDecode_record {T:CompactClaimTable} {id:ℕ} {xs:List (ℕ×ℕ×ℕ)}
    (h:∀ r∈xs,r.1+r.2.1≤144):
    upperDecodeAux (T.record id) xs=upperDecodeAux (T.raw id) xs := by
  induction xs with
  | nil=>rfl
  | cons r rs ih=>
    rcases r with ⟨off,len,dst⟩
    rw [upperDecodeAux,upperDecodeAux,compactRecord_field (h (off,len,dst) List.mem_cons_self),
      ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))]

theorem compactField_word {T:CompactClaimTable} {C width l id:ℕ}
    (hl:l<width) (h:planeWord C width l 256=T.record id):
    planeWord (planeUpperDecode C width) width l 256=(T.claim id).word := by
  rw [planeUpperDecode_extract hl,h]
  unfold upperDecode CompactClaimTable.claim
  apply upperDecode_record
  intro r hr
  simp [upperRows] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem compactField_record {T:CompactClaimTable} {C width l id off n:ℕ}
    (hl:l<width) (h:planeWord C width l 256=T.record id) (hf:off+n≤144):
    planeWord (planeField C width off n) width l n=laneSlice (T.raw id>>>off) n 0 := by
  rw [planeField_extract hl,planeWord_field_crop (total:=256) (by omega),h,compactRecord_field hf]

theorem compactField_n {T:CompactClaimTable} {C width l id:ℕ}
    (hl:l<width) (h:planeWord C width l 256=T.record id):
    planeWord (planeField C width 120 5) width l 5=(T.claim id).n :=
  compactField_record hl h (by decide)

theorem compactField_k {T:CompactClaimTable} {C width l id:ℕ}
    (hl:l<width) (h:planeWord C width l 256=T.record id):
    planeWord (planeField C width 125 5) width l 5=(T.claim id).k :=
  compactField_record hl h (by decide)

theorem compactField_b {T:CompactClaimTable} {C width l id:ℕ}
    (hl:l<width) (h:planeWord C width l 256=T.record id):
    planeWord (planeField C width 130 5) width l 5=(T.claim id).b :=
  compactField_record hl h (by decide)

theorem compactField_id {T:CompactClaimTable} {C width l id:ℕ}
    (h:planeWord C width l 256=T.record id) (hi:id<2^32):
    planeWord (C>>>(width*144)) width l 32=id := by
  rw [planeWord_field_crop (total:=256) (by decide),h,laneSlice_zero,Nat.shiftRight_eq_div_pow,T.record_id,Nat.mod_eq_of_lt hi]

theorem compactEarlier_record {T:CompactClaimTable} {P Q width l pid qid:ℕ}
    (hl:l<width)
    (hp:planeWord P width l 256=T.record pid) (hq:planeWord Q width l 256=T.record qid)
    (hpid:pid<2^32) (hqid:qid<2^32)
    (h:planeLessAllCheck (Q>>>(width*144)) (P>>>(width*144)) width 32
      (planeFullMask width)=true):qid<pid := by
  have hh:=planeLessAllCheck_sound hl
    (by simp [planeFullMask,Nat.shiftLeft_eq,hl,Nat.testBit_two_pow_sub_one]) h
  rw [compactField_id hq hqid,compactField_id hp hpid] at hh
  exact hh

theorem compactSizeBound {T:CompactClaimTable} {W width l id:ℕ}
    (hl:l<width) (hr:planeWord W width l 256=T.record id)
    (hn:planeLessAllCheck (planeField W width 120 5) (planeConst width 5 17) width 5
      (planeFullMask width)=true):(T.claim id).n≤16 := by
  have hm:(planeFullMask width).testBit l=true:=by simp [planeFullMask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hl]
  have hN:=planeLessAllCheck_sound hl hm hn
  rw [compactField_n hl hr,planeConst_extract hl (by decide :17<2^5)] at hN
  omega

#print axioms compactField_word
#print axioms compactEarlier_record
#print axioms compactSizeBound
end SelectionProjection.Certificate.WideGeneral
