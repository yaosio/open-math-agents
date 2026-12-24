import DiagonalBatchGroupFast
import PackLaneList
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset
def diagonalCacheCheck (B : CachedWideBatch) : Bool :=
  diagonalBatchCheck B.base &&
  allNat B.lanes.size (fun i=>B.lanes[i]!.check B.base i)
def DiagonalCacheLookupSound (L : CacheLookup) : Prop :=
  ∀ i B,L i=some B → diagonalCacheCheck B=true
theorem diagonalCacheCheck_sound {B : CachedWideBatch} (h:diagonalCacheCheck B=true) :
    diagonalBatchCheck B.base=true ∧ ∀ (i : ℕ) (r : LaneRecord),B.lanes[i]?=some r  →  r.check B.base i=true := by
  simp only [diagonalCacheCheck,Bool.and_eq_true,allNat_iff] at h
  refine ⟨h.1,?_⟩
  intro i r hr
  obtain ⟨hi,he⟩:=Array.getElem?_eq_some_iff.mp hr
  have hh:=h.2 ⟨i,hi⟩
  change B.lanes[i]!.check B.base i=true at hh
  rw [getElem!_pos B.lanes i hi,he] at hh
  exact hh

def CachedWideBatch.diagonalPackedCheck (B : CachedWideBatch) : Bool :=
  diagonalBatchCheck B.base &&
  B.lanes.toList.all (fun a=>decide a.bounded) &&
  decide (B.base.WP=packLaneList 256 (B.lanes.toList.map LaneRecord.P) ∧
    B.base.WQ=packLaneList 256 (B.lanes.toList.map LaneRecord.Q) ∧
    B.base.WS=packLaneList 256 (B.lanes.toList.map LaneRecord.kept) ∧
    B.base.WT=packLaneList 256 (B.lanes.toList.map LaneRecord.target) ∧
    B.base.WE=packLaneList 256 (B.lanes.toList.map LaneRecord.extra) ∧
    B.base.coverage=packLaneList 256 (B.lanes.toList.map LaneRecord.cover))

theorem CachedWideBatch.diagonalPackedCheck_sound {B : CachedWideBatch} (h:B.diagonalPackedCheck=true) :
    diagonalCacheCheck B=true := by
  simp only [CachedWideBatch.diagonalPackedCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hb,hbounds⟩,hP,hQ,hS,hT,hE,hC⟩:=h
  simp only [diagonalCacheCheck,Bool.and_eq_true,allNat_iff,LaneRecord.check,decide_eq_true_eq]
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

structure CheckedDiagonalBatch where
  data : CachedWideBatch
  sound : diagonalCacheCheck data=true

def localDiagonalLookup (prior : Array CheckedDiagonalBatch) : CacheLookup :=
  fun i=>prior[i]?.map CheckedDiagonalBatch.data

theorem localDiagonalLookup_sound (prior : Array CheckedDiagonalBatch) :
    DiagonalCacheLookupSound (localDiagonalLookup prior) := by
  intro i q h
  unfold localDiagonalLookup at h
  cases he:prior[i]? with
  | none=>simp [he] at h
  | some c=>
    simp only [he,Option.map_some,Option.some.injEq] at h
    rw [←h]
    exact c.sound

#print axioms CachedWideBatch.diagonalPackedCheck_sound
end SelectionProjection.Certificate.WideGeneral
