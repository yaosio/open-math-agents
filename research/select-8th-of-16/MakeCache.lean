import PackLaneList
namespace SelectionProjection.Certificate.WideGeneral

/-- The cache is itself the source of the wide words. No second copy
of parent/target/retained/coverage data is stored in the certificate. -/
def makeCache (log : ℕ) (routes : DirectRoute) (renamed : ℕ)
    (lanes : Array LaneRecord) : CachedWideBatch :=
  ⟨⟨log,
    packLaneList 256 (lanes.toList.map LaneRecord.P),
    packLaneList 256 (lanes.toList.map LaneRecord.Q),
    packLaneList 256 (lanes.toList.map LaneRecord.kept),
    packLaneList 256 (lanes.toList.map LaneRecord.target),
    packLaneList 256 (lanes.toList.map LaneRecord.extra),
    routes,renamed,
    packLaneList 256 (lanes.toList.map LaneRecord.cover)⟩,lanes⟩

theorem makeCache_sound {log : ℕ} {routes : DirectRoute} {renamed : ℕ}
    {lanes : Array LaneRecord}
    (hb:(makeCache log routes renamed lanes).base.check=true)
    (hl:lanes.toList.all (fun a=>decide a.bounded)=true) :
    (makeCache log routes renamed lanes).check=true := by
  apply CachedWideBatch.packedCheck_sound
  simp only [CachedWideBatch.packedCheck,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hb,hl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms makeCache_sound
end SelectionProjection.Certificate.WideGeneral
