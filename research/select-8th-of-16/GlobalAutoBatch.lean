import GlobalProofTree
import AutoCoverage
import DeltaRunTree
namespace SelectionProjection.Certificate.WideGeneral

/-- The reusable grouped-batch object contains only independent data.
All definitions and proof wrappers used by thousands of instances
are factored into this one checker and soundness theorem. -/
structure GlobalAutoBatch where
  logWidth : ℕ
  pRuns : RunTable
  qRuns : RunTable
  qRoute : Route
  coords : Route
  d : ℕ
  u : ℕ
  reverse : ℕ
  vertexRoute : Route

def GlobalAutoBatch.width (B:GlobalAutoBatch):ℕ:=2^B.logWidth

def GlobalAutoBatch.pc {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h):ℕ :=
  strictNat (B.pRuns.packWith t.fastRecord 256) fun v=>
    coordRouteWord v (B.logWidth+8) B.coords

def GlobalAutoBatch.qc {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h):ℕ :=
  strictNat (B.qRuns.packWith t.fastRecord 256) fun v=>
  strictNat (coordRouteWord v (B.logWidth+8) B.coords) fun w=>
    planeRoute w B.width 8 B.qRoute

def GlobalAutoBatch.check {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h) (count:ℕ):Bool :=
  B.pRuns.idsValid count && B.qRuns.idsValid count &&
  decide (B.pRuns.size=B.width) && decide (B.qRuns.size=B.width) &&
  coordTransposeCheck B.logWidth 8 B.coords &&
  B.qRoute.all (planeStageValid B.width) &&
  compactAutoCutBatchCheck (B.pc t) (B.qc t) B.d B.u B.reverse
    B.pRuns.starts B.width 7 B.vertexRoute

theorem GlobalAutoBatch.sound {h count:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (hcheck:B.check t count=true):
    ∀ i,B.pRuns.idMask.testBit i=true→
      (∀ j,j<i→((t.table count).claim j).Sound)→((t.table count).claim i).Sound := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hcheck
  obtain ⟨hpv,hqv,hps,hqs,hcoords,hroute,hcheck⟩:=hcheck
  let T:=t.table count
  let PC:=B.pc t
  let QC:=B.qc t
  let S:=compactAutoS PC B.d B.u B.width
  let J:=compactAutoJ PC B.d B.width
  let C:=compactAutoC PC QC S B.reverse B.width B.vertexRoute
  let E:=compactAutoE PC B.width
  let parent:=B.pRuns.lookup
  let target:=fun a=>B.qRuns.lookup (bitRouteMap B.qRoute a)
  have hfull:compactStrictFullBatchCheck PC QC B.d B.u S C B.reverse J E
      B.pRuns.starts B.width 7 B.vertexRoute=true:=
    compactAutoBatchCheck_sound (compactAutoCutBatchCheck_sound hcheck)
  have hrecP (a:ℕ) (ha:a<B.width):planeWord PC B.width a 256=T.record (parent a) := by
    simp only [PC,pc,strictNat_eq,parent]
    exact fastCompactGather_record (T:=T) (f:=t.fastRecord) (R:=B.pRuns)
      (A:=B.pRuns.packWith t.fastRecord 256)
      (B:=coordRouteWord (B.pRuns.packWith t.fastRecord 256) (B.logWidth+8) B.coords)
      (k:=B.logWidth) (l:=a) (coords:=B.coords) (route:=[])
      (fun i hi=>t.fastRecord_eq hCapacity hi) hpv hCount hps rfl hcoords rfl rfl rfl ha
  have hrecQ (a:ℕ) (ha:a<B.width):planeWord QC B.width a 256=T.record (target a) := by
    simp only [QC,qc,strictNat_eq,target]
    exact fastCompactGather_record (T:=T) (f:=t.fastRecord) (R:=B.qRuns)
      (A:=B.qRuns.packWith t.fastRecord 256)
      (B:=coordRouteWord (B.qRuns.packWith t.fastRecord 256) (B.logWidth+8) B.coords)
      (k:=B.logWidth) (l:=a) (coords:=B.coords) (route:=B.qRoute)
      (fun i hi=>t.fastRecord_eq hCapacity hi) hqv hCount hqs rfl hcoords rfl hroute rfl ha
  have hpBound (a:ℕ) (ha:a<B.width):parent a<2^32 :=
    (RunTable.lookup_idsBound hpv (by rw [hps];exact ha)).trans_le hCount
  have hqBound (a:ℕ) (ha:a<B.width):target a<2^32 :=
    (RunTable.lookup_idsBound hqv (by rw [hqs];exact planeRoute_index_bound ha hroute)).trans_le hCount
  have hgroup (a:ℕ) (ha:a<B.width):
      ∀ i j:Fin (T.claim (parent a)).n,i≠j→
      (planeWord C B.width a 256).testBit (16*i.val+j.val)=true→
      ∃ ref,ref<parent a ∧ ((T.claim ref).Sound→∀ x y:Tree (T.claim (parent a)).n,
        ¬selectsWithin (.cmp i j x y) (rel (wordMatrix (T.claim (parent a)).n
          (T.claim (parent a)).word)) (T.claim (parent a)).k (T.claim (parent a)).b) := by
    intro i j hne hc
    have hh:=compactStrictCheck_sound ha (hrecP a ha) (hrecQ a ha)
      (hpBound a ha) (hqBound a ha) (compactStrictFullBatchCheck_sound hfull).1
    exact ⟨target a,hh.1,fun hs=>hh.2 hs i j hne hc⟩
  intro i hi he
  obtain ⟨l,hl,heq,hs⟩:=RunTable.start_exists hi
  have hlb:l<B.width:=by rw [hps] at hl;exact hl
  have heq2:parent l=i:=heq
  have hh:=compactParentBatch_sound hlb hs hrecP hpBound hgroup
    (compactStrictFullBatchCheck_sound hfull).2 (by rw [heq2];exact he)
  rwa [heq2] at hh

def GlobalAutoBatch.proof {h count:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (hc:B.check t count=true):GlobalBatchProof (t.table count) :=
  ⟨B.pRuns.idMask,B.sound t hCapacity hCount hc⟩

#print axioms GlobalAutoBatch.sound
end SelectionProjection.Certificate.WideGeneral
