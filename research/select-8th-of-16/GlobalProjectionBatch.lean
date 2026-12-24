import CompactProjectionLinked
namespace SelectionProjection.Certificate.WideGeneral
def compactProjectionCheck (PC QC D U R Charge width:ℕ) (rs:Route):Bool :=
  strictNat PC fun pc=>
  strictNat QC fun qc=>
  strictNat D fun d=>
  strictNat U fun u=>
  strictNat R fun r=>
  strictNat Charge fun charge=>
  strictNat (planeUpperDecode pc width) fun p=>
  strictNat (planeOrient (planeUpperDecode qc width) r width) fun q=>
  strictNat (planeField pc width 120 5) fun n=>
  strictNat (planeField qc width 120 5) fun m=>
  strictNat (planeField pc width 125 5) fun k=>
  strictNat (planeField qc width 125 5) fun rk=>
  strictNat (planeField pc width 130 5) fun b=>
  strictNat (planeField qc width 130 5) fun qb=>
  strictNat (planePop d width 16) fun dc=>
  strictNat (planePop u width 16) fun uc=>
  strictNat (planeRange16 n width) fun f=>
  strictNat (planeRange16 m width) fun t=>
  strictNat (f^^^(f&&&(d|||u))) fun kept=>
  strictNat (planeAddAux k (planeFull width 5^^^dc) width (planeFullMask width) 5).1 fun j=>
  strictNat (planeVertexRoute (q|||planeDiag t width) width rs) fun w=>
  strictNat (planeChargedX p f d u width) fun x=>
  strictNat (planeChargedY p f d u width) fun y=>
  strictNat (planePop x width 16) fun xc=>
  strictNat (planePop y width 16) fun yc=>
  strictNat (planeAddAux xc yc width 0 5).1 fun chargeSum=>
  strictNat (planeAddAux chargeSum (planeConst width 5 1) width 0 5).1 fun chargeNext=>
  strictNat (planeAddAux b (planeConst width 5 1) width 0 5).1 fun bNext=>
  strictNat (planeAddAux dc uc width 0 5).1 fun du=>
  strictNat (planeAddAux j rk width 0 5).1 fun sum=>
  strictNat (planeAddAux sum (planeConst width 5 1) width 0 5).1 fun next=>
  strictNat (planeAddAux qb charge width 0 5).1 fun budgetSum=>
  strictNat (planeAddAux budgetSum (planeConst width 5 1) width 0 5).1 fun budgetNext=>
    decide (r<2^width) &&
    planeLessAllCheck n (planeConst width 5 17) width 5 (planeFullMask width) &&
    planeLessAllCheck m (planeConst width 5 17) width 5 (planeFullMask width) &&
    planeLessAllCheck (qc>>>(width*144)) (pc>>>(width*144)) width 32 (planeFullMask width) &&
    planeAddCheck j rk sum width 5 &&
    planeAddCheck sum (planeConst width 5 1) next width 5 &&
    planeEqMasked m next r width 3 &&
    planeEqMasked j rk (planeFullMask width^^^r) width 3 &&
    planeAddCheck xc yc chargeSum width 5 &&
    planeAddCheck chargeSum (planeConst width 5 1) chargeNext width 5 &&
    planeLessAllCheck charge chargeNext width 5 (planeFullMask width) &&
    planeLessAllCheck charge bNext width 5 (planeFullMask width) &&
    planeAddCheck b (planeConst width 5 1) bNext width 5 &&
    planeAddCheck qb charge budgetSum width 5 &&
    planeAddCheck budgetSum (planeConst width 5 1) budgetNext width 5 &&
    planeLessAllCheck b budgetNext width 5 (planeFullMask width) &&
    planeCutMasksCheck p f d u kept width &&
    decide (p&&&planeAscendingMask width=p) &&
    decide (q&&&planeDiagMask width=0) &&
    planeAddCheck dc uc du width 5 &&
    planeAddCheck du m n width 5 &&
    planeAddCheck dc j k width 5 &&
    planeLessAllCheck j m width 5 (planeFullMask width) &&
    rs.all (planeVertexValid width) &&
    planeRefCheck p kept w width


theorem compactProjectionCheck_sound {T:CompactClaimTable}
    {PC QC D U R Charge width l pid qid:ℕ} {rs:Route}
    (hl:l<width)
    (hp:planeWord PC width l 256=T.record pid)
    (hq:planeWord QC width l 256=T.record qid)
    (hpid:pid<2^32) (hqid:qid<2^32)
    (h:compactProjectionCheck PC QC D U R Charge width rs=true):
    qid<pid ∧ ((T.claim qid).Sound→(T.claim pid).Sound) := by
  simp only [compactProjectionCheck,strictNat_eq,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨hR,hn,hm,hEarlier,hRankAdd,hRankNext,hRankRev,hRankFwd,
    hChargeSum,hChargeNext,hCharge,hCB,hCBadd,hBudgetSum,hBudgetNext,hBudgetLess,hCut,hAsc,hDiag,
    hDU,hSize,hRank,hLess,hRoute,hRef⟩:=h
  have hpn:=compactSizeBound hl hp hn
  have hqn:=compactSizeBound hl hq hm
  exact planeCompactProjection_sound hl hR hp hq hpid hqid hpn hqn
    rfl rfl rfl rfl rfl rfl rfl rfl hEarlier hRankAdd hRankNext hRankRev hRankFwd
    hChargeSum hChargeNext hCharge hCB hCBadd hBudgetSum hBudgetNext hBudgetLess
    hDU hSize hRank hLess hCut hAsc hDiag hRoute hRef

def GlobalAutoBatch.checkProjection {h:ℕ} (B:GlobalAutoBatch) (charge:ℕ) (t:BlockTree h) (count:ℕ):Bool :=
  B.pRuns.idsValid count && B.qRuns.idsValid count &&
  decide (B.pRuns.size=B.width) && decide (B.qRuns.size=B.width) &&
  coordTransposeCheck B.logWidth 8 B.coords &&
  B.qRoute.all (planeStageValid B.width) &&
  compactProjectionCheck (B.pc t) (B.qc t) B.d B.u B.reverse charge B.width B.vertexRoute
theorem GlobalAutoBatch.soundProjection {h count:ℕ} (B:GlobalAutoBatch) (charge:ℕ) (t:BlockTree h)
    (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (hcheck:B.checkProjection charge t count=true):
    ∀ i,B.pRuns.idMask.testBit i=true→
      (∀ j,j<i→((t.table count).claim j).Sound)→((t.table count).claim i).Sound := by
  simp only [checkProjection,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hcheck
  obtain ⟨hpv,hqv,hps,hqs,hcoords,hroute,hcheck⟩:=hcheck
  let T:=t.table count
  let PC:=B.pc t
  let QC:=B.qc t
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

  intro i hi he
  obtain ⟨l,hl,heq,_⟩:=RunTable.start_exists hi
  have hlb:l<B.width:=by rw [hps] at hl;exact hl
  have hh:=compactProjectionCheck_sound hlb (hrecP l hlb) (hrecQ l hlb)
     (hpBound l hlb) (hqBound l hlb) hcheck
  rw [show parent l=i from heq] at hh
  exact hh.2 (he _ hh.1)

def GlobalAutoBatch.proofProjection {h count:ℕ} (B:GlobalAutoBatch) (charge:ℕ) (t:BlockTree h)
    (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (hc:B.checkProjection charge t count=true):GlobalBatchProof (t.table count) :=
  ⟨B.pRuns.idMask,B.soundProjection charge t hCapacity hCount hc⟩

#print axioms GlobalAutoBatch.proofProjection

end SelectionProjection.Certificate.WideGeneral
