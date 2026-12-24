import CompactChargedCheck
namespace SelectionProjection.Certificate.WideGeneral
def GlobalAutoBatch.checkCharged {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h) (count:ℕ):Bool :=
  B.pRuns.idsValid count && B.qRuns.idsValid count &&
  decide (B.pRuns.size=B.width) && decide (B.qRuns.size=B.width) &&
  coordTransposeCheck B.logWidth 8 B.coords &&
  B.qRoute.all (planeStageValid B.width) &&
  strictNat (B.pc t) fun pc=>
  strictNat (B.qc t) fun qc=>
  strictNat (compactAutoS pc B.d B.u B.width) fun s=>
  strictNat (compactAutoJ pc B.d B.width) fun j=>
  strictNat (compactChargedC pc qc B.d B.u s B.reverse B.width B.vertexRoute) fun c=>
  compactChargedCheck pc qc B.d B.u s B.reverse j B.width B.vertexRoute &&
  compactParentBatchCheck pc c (compactAutoE pc B.width) B.pRuns.starts B.width 7

theorem GlobalAutoBatch.soundCharged {h count:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (hcheck:B.checkCharged t count=true):
    ∀ i,B.pRuns.idMask.testBit i=true→
      (∀ j,j<i→((t.table count).claim j).Sound)→((t.table count).claim i).Sound := by
  simp only [checkCharged,strictNat_eq,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hcheck
  obtain ⟨hpv,hqv,hps,hqs,hcoords,hroute,hcheck,hparent⟩:=hcheck
  let T:=t.table count
  let PC:=B.pc t
  let QC:=B.qc t
  let S:=compactAutoS PC B.d B.u B.width
  let J:=compactAutoJ PC B.d B.width
  let C:=compactChargedC PC QC B.d B.u S B.reverse B.width B.vertexRoute
  let E:=compactAutoE PC B.width
  let parent:=B.pRuns.lookup
  let target:=fun a=>B.qRuns.lookup (bitRouteMap B.qRoute a)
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
    have hh:=compactChargedCheck_sound ha (hrecP a ha) (hrecQ a ha)
      (hpBound a ha) (hqBound a ha) hcheck
    exact ⟨target a,hh.1,fun hs=>hh.2 hs i j hne hc⟩
  intro i hi he
  obtain ⟨l,hl,heq,hs⟩:=RunTable.start_exists hi
  have hlb:l<B.width:=by rw [hps] at hl;exact hl
  have heq2:parent l=i:=heq
  have hh:=compactParentBatch_sound hlb hs hrecP hpBound hgroup
    hparent (by rw [heq2];exact he)
  rwa [heq2] at hh

def GlobalAutoBatch.proofCharged {h count:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (hc:B.checkCharged t count=true):GlobalBatchProof (t.table count) :=
  ⟨B.pRuns.idMask,B.soundCharged t hCapacity hCount hc⟩


#print axioms GlobalAutoBatch.proofCharged
end SelectionProjection.Certificate.WideGeneral
