import CachedWideLedger
namespace SelectionProjection.Certificate.WideGeneral

def packLaneList (width : ℕ) : List ℕ → ℕ
  | []=>0
  | x::xs=>(x&&&(2^width-1)) ||| (packLaneList width xs<<<width)

theorem packLaneList_at {width : ℕ} {xs : List ℕ} {l x : ℕ}
    (h:xs[l]?=some x) :
    laneSlice (packLaneList width xs) width l=x&&&(2^width-1) := by
  induction xs generalizing l with
  | nil=>simp at h
  | cons a xs ih =>
    cases l with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst x
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [packLaneList,laneSlice_bit,Nat.zero_mul,Nat.zero_add,Nat.testBit_and,
        Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      by_cases hi:i<width
      · have hd:¬width≤i:=by omega
        simp [hi,hd]
      · simp [hi,Bool.and_false]
    | succ l =>
      simp only [List.getElem?_cons_succ] at h
      have hh:=congrArg (fun w:ℕ=>w.testBit (0:ℕ)) (ih h) -- used via statement below
      apply Nat.eq_of_testBit_eq
      intro i
      have ht:=congrArg (fun w:ℕ=>w.testBit i) (ih h)
      rw [laneSlice_bit,Nat.testBit_and,Nat.testBit_two_pow_sub_one] at ht
      simp only [packLaneList,laneSlice_bit,Nat.testBit_and,Nat.testBit_or,
        Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      have hd:width≤width*(l+1)+i := by
        rw [Nat.mul_succ];omega
      have he : width*(l+1)+i-width=width*l+i := by rw [Nat.mul_succ];omega
      have hf:¬width*(l+1)+i<width := by omega
      simp [hd,he,hf] 
      exact ht

theorem packLaneList_at_bound {width : ℕ} {xs : List ℕ} {l x : ℕ}
    (h:xs[l]?=some x) (hb:x<2^width) :
    laneSlice (packLaneList width xs) width l=x := by
  rw [packLaneList_at h]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases hi:i<width
  · simp [hi]
  · have hz:x.testBit i=false :=
      Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi,hz]

def LaneRecord.bounded (a : LaneRecord) : Prop :=
  a.P<2^256 ∧ a.Q<2^256 ∧ a.kept<2^256 ∧ a.target<2^256 ∧
  a.extra<2^256 ∧ a.cover<2^256
instance (a : LaneRecord) : Decidable a.bounded := by
  unfold LaneRecord.bounded
  infer_instance

def CachedWideBatch.packedCheck (B : CachedWideBatch) : Bool :=
  B.base.check &&
  B.lanes.toList.all (fun a=>decide a.bounded) &&
  decide (B.base.WP=packLaneList 256 (B.lanes.toList.map LaneRecord.P) ∧
    B.base.WQ=packLaneList 256 (B.lanes.toList.map LaneRecord.Q) ∧
    B.base.WS=packLaneList 256 (B.lanes.toList.map LaneRecord.kept) ∧
    B.base.WT=packLaneList 256 (B.lanes.toList.map LaneRecord.target) ∧
    B.base.WE=packLaneList 256 (B.lanes.toList.map LaneRecord.extra) ∧
    B.base.coverage=packLaneList 256 (B.lanes.toList.map LaneRecord.cover))

theorem CachedWideBatch.packedCheck_sound {B : CachedWideBatch} (h:B.packedCheck=true) :
    B.check=true := by
  simp only [CachedWideBatch.packedCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hb,hbounds⟩,hP,hQ,hS,hT,hE,hC⟩:=h
  simp only [CachedWideBatch.check,Bool.and_eq_true,allNat_iff,LaneRecord.check,decide_eq_true_eq]
  refine ⟨hb,?_⟩
  intro i
  have hi:i.val<B.lanes.size:=i.isLt
  let a:=B.lanes[i.val]!
  have ha : B.lanes[i.val]?=some a := by
    rw [Array.getElem?_eq_some_iff]
    exact ⟨hi,by simp [a,hi]⟩
  have hm : a∈B.lanes := Array.mem_iff_getElem?.mpr ⟨i.val,ha⟩
  obtain ⟨bP,bQ,bS,bT,bE,bC⟩:=hbounds a (by simpa using hm)
  have hlist : B.lanes.toList[i.val]?=some a := by simpa using ha
  have select (f : LaneRecord → ℕ) : (B.lanes.toList.map f)[i.val]?=some (f a) := by
    simp only [List.getElem?_map,hlist,Option.map_some]
  exact ⟨(packLaneList_at_bound (select LaneRecord.P) bP |>.symm.trans (congrArg (fun w=>laneSlice w 256 i.val) hP).symm),
    (packLaneList_at_bound (select LaneRecord.Q) bQ |>.symm.trans (congrArg (fun w=>laneSlice w 256 i.val) hQ).symm),
    (packLaneList_at_bound (select LaneRecord.kept) bS |>.symm.trans (congrArg (fun w=>laneSlice w 256 i.val) hS).symm),
    (packLaneList_at_bound (select LaneRecord.target) bT |>.symm.trans (congrArg (fun w=>laneSlice w 256 i.val) hT).symm),
    (packLaneList_at_bound (select LaneRecord.extra) bE |>.symm.trans (congrArg (fun w=>laneSlice w 256 i.val) hE).symm),
    (packLaneList_at_bound (select LaneRecord.cover) bC |>.symm.trans (congrArg (fun w=>laneSlice w 256 i.val) hC).symm)⟩

#print axioms CachedWideBatch.packedCheck_sound
end SelectionProjection.Certificate.WideGeneral
