import CachedTransposeMasks
namespace SelectionProjection.Certificate.WideGeneral

/-- The entire coordinate-transpose route is constant for a width.
Its exact masks can be supplied once and verified, then reused by all
gathers rather than regenerating their millions of bits repeatedly. -/
theorem cachedCoordRoute_eq (W t:ℕ) (rs:Route):
    cachedBitRoute W (rs.map fun r=>(2^r.2-2^r.1,idxMask t r.1 r.2))
      =coordRouteWord W t rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>rcases r; simp [cachedBitRoute,strictNat_eq,coordRouteWord,idxSwap,ih]

structure CachedCoord (logWidth:ℕ) (coords:Route) where
  tr:BitRoute
  tr_ok:tr=coords.map fun r=>(2^r.2-2^r.1,idxMask (logWidth+8) r.1 r.2)

def GlobalAutoBatch.pcCached {h:ℕ} (B:GlobalAutoBatch) (K:CachedCoord B.logWidth B.coords)
    (t:BlockTree h):ℕ :=
  strictNat (B.pRuns.packWith t.fastRecord 256) fun v=>cachedBitRoute v K.tr

def GlobalAutoBatch.qcCached {h:ℕ} (B:GlobalAutoBatch) (K:CachedCoord B.logWidth B.coords)
    (t:BlockTree h):ℕ :=
  strictNat (B.qRuns.packWith t.fastRecord 256) fun v=>
  strictNat (cachedBitRoute v K.tr) fun w=>planeRoute w B.width 8 B.qRoute

theorem GlobalAutoBatch.pcCached_eq {h:ℕ} (B:GlobalAutoBatch) (K:CachedCoord B.logWidth B.coords)
    (t:BlockTree h):B.pcCached K t=B.pc t := by
  simp only [pcCached,pc,strictNat_eq,K.tr_ok,cachedCoordRoute_eq]
theorem GlobalAutoBatch.qcCached_eq {h:ℕ} (B:GlobalAutoBatch) (K:CachedCoord B.logWidth B.coords)
    (t:BlockTree h):B.qcCached K t=B.qc t := by
  simp only [qcCached,qc,strictNat_eq,K.tr_ok,cachedCoordRoute_eq]

def GlobalAutoBatch.checkAllCached {h:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (K:CachedCoord B.logWidth B.coords)
    (t:BlockTree h) (count:ℕ):Bool :=
  B.pRuns.idsValid count && B.qRuns.idsValid count &&
  decide (B.pRuns.size=B.width) && decide (B.qRuns.size=B.width) &&
  coordTransposeCheck B.logWidth 8 B.coords &&
  B.qRoute.all (planeStageValid B.width) &&
  compactAutoCachedTransposeCheck (B.pcCached K t) (B.qcCached K t) B.d B.u B.reverse
    B.pRuns.starts B.width 7 M.diag M.asc B.vertexRoute M.tr

theorem GlobalAutoBatch.checkAllCached_sound {h count:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (K:CachedCoord B.logWidth B.coords)
    (t:BlockTree h) (hc:B.checkAllCached M K t count=true):B.checkCached M t count=true := by
  simpa only [checkAllCached,checkCached,pcCached_eq,qcCached_eq] using hc

def GlobalAutoBatch.proofAllCached {h count:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (K:CachedCoord B.logWidth B.coords)
    (t:BlockTree h) (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (hc:B.checkAllCached M K t count=true):GlobalBatchProof (t.table count) :=
  B.proofCached M t hCapacity hCount (B.checkAllCached_sound M K t hc)

#print axioms GlobalAutoBatch.proofAllCached
end SelectionProjection.Certificate.WideGeneral
