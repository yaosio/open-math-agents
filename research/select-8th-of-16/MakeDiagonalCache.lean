import DiagonalCacheFast
import MakeCache
namespace SelectionProjection.Certificate.WideGeneral
theorem makeDiagonalCache_sound {log : ℕ} {routes : DirectRoute} {renamed : ℕ}
    {lanes : Array LaneRecord}
    (hb:diagonalBatchCheck (makeCache log routes renamed lanes).base=true)
    (hl:lanes.toList.all (fun a=>decide a.bounded)=true) :
    diagonalCacheCheck (makeCache log routes renamed lanes)=true := by
  simp only [diagonalCacheCheck,Bool.and_eq_true,allNat_iff,LaneRecord.check,decide_eq_true_eq]
  refine ⟨hb,?_⟩
  intro i
  let a:=lanes[i.val]!
  have hi:i.val<lanes.size:=i.isLt
  have ha:lanes[i.val]?=some a := by
    rw [Array.getElem?_eq_some_iff]
    exact ⟨hi,by simp [a,hi]⟩
  have hm:a∈lanes:=Array.mem_iff_getElem?.mpr ⟨i.val,ha⟩
  have hbounds : ∀ a∈lanes.toList,a.bounded := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hl
  obtain ⟨bP,bQ,bS,bT,bE,bC⟩:=hbounds a (by simpa using hm)
  have hlist : lanes.toList[i.val]?=some a := by simpa using ha
  have select (f : LaneRecord → ℕ) : (lanes.toList.map f)[i.val]?=some (f a) := by
    simp only [List.getElem?_map,hlist,Option.map_some]
  exact ⟨(packLaneList_at_bound (select LaneRecord.P) bP).symm,
    (packLaneList_at_bound (select LaneRecord.Q) bQ).symm,
    (packLaneList_at_bound (select LaneRecord.kept) bS).symm,
    (packLaneList_at_bound (select LaneRecord.target) bT).symm,
    (packLaneList_at_bound (select LaneRecord.extra) bE).symm,
    (packLaneList_at_bound (select LaneRecord.cover) bC).symm⟩

#print axioms makeDiagonalCache_sound
end SelectionProjection.Certificate.WideGeneral
