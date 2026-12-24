import FastRectOps
namespace SelectionProjection.Certificate.WideGeneral
def compactAutoFastRectCheck (PC QC D U R Start width s diag asc:ℕ) (rs:Route) (tr:BitRoute):Bool :=
  strictNat PC fun pc=>
  strictNat QC fun qc=>
  strictNat D fun d=>
  strictNat U fun u=>
  strictNat R fun r=>
  strictNat diag fun diag=>
  strictNat asc fun asc=>
  strictNat (planeUpperDecode pc width) fun p=>
  strictNat (cachedOrient (planeUpperDecode qc width) r width tr) fun q=>
  strictNat (planeField pc width 120 5) fun n=>
  strictNat (planeField qc width 120 5) fun m=>
  strictNat (planeField pc width 125 5) fun k=>
  strictNat (planeField qc width 125 5) fun rk=>
  strictNat (planeField pc width 130 5) fun b=>
  strictNat (planeField qc width 130 5) fun qb=>
  strictNat (planePop d width 16) fun dc=>
  strictNat (planePop u width 16) fun uc=>
  strictNat (planeRange16Fast n width) fun f=>
  strictNat (planeRange16Fast m width) fun t=>
  strictNat (f^^^(f&&&(d|||u))) fun kept=>
  strictNat (planeAddAux k (planeFull width 5^^^dc) width (planeFullMask width) 5).1 fun j=>
  strictNat (planeVertexRouteFast (q|||(planeRectFast t t width tr&&&diag)) width tr rs) fun w=>
  strictNat (((w&&&planeRectFast kept kept width tr)|||(planeRectFast f f width tr^^^(planeRectFast f f width tr&&&planeRectFast kept kept width tr)))&&&(planeRectFast f f width tr^^^(planeRectFast f f width tr&&&diag))) fun c=>
  strictNat (planeSegmentUnion (pc>>>(width*144)) (c|||cachedBitRoute c tr) width s) fun union=>
  strictNat ((planeRectFast f f width tr&&&(planeFull width 256^^^(p|||cachedBitRoute p tr|||(planeRectFast f f width tr&&&diag))))&&&repeatWord Start width 8) fun need=>
  strictNat (planeAddAux dc uc width 0 5).1 fun du=>
  strictNat (planeAddAux j rk width 0 5).1 fun sum=>
  strictNat (planeAddAux sum (planeConst width 5 1) width 0 5).1 fun next=>
  strictNat (planeAddAux qb (planeConst width 5 2) width 0 5).1 fun budgetNext=>
    decide (r<2^width) &&
    planeLessAllCheck n (planeConst width 5 17) width 5 (planeFullMask width) &&
    planeLessAllCheck m (planeConst width 5 17) width 5 (planeFullMask width) &&
    planeLessAllCheck (qc>>>(width*144)) (pc>>>(width*144)) width 32 (planeFullMask width) &&
    planeAddCheck j rk sum width 5 &&
    planeAddCheck sum (planeConst width 5 1) next width 5 &&
    planeEqMasked m next r width 3 &&
    planeEqMasked j rk (planeFullMask width^^^r) width 3 &&
    planeAddCheck qb (planeConst width 5 2) budgetNext width 5 &&
    planeLessAllCheck b budgetNext width 5 (planeFullMask width) &&
    planeCutMasksFastCheck p f d u kept width tr &&
    decide (p&&&asc=p) &&
    decide (q&&&diag=0) &&
    planeAddCheck dc uc du width 5 &&
    planeAddCheck du m n width 5 &&
    planeAddCheck dc j k width 5 &&
    planeLessAllCheck j m width 5 (planeFullMask width) &&
    rs.all (planeVertexValid width) &&
    decide (((p&&&planeRectFast kept kept width tr)|||(planeRectFast kept kept width tr&&&diag))&&&w=((p&&&planeRectFast kept kept width tr)|||(planeRectFast kept kept width tr&&&diag))) &&
    decide (Start<2^width) &&
    planeLessAllCheck n (planeConst width 5 17) width 5 Start &&
    planeLessAllCheck 0 b width 5 Start &&
    decide (union&&&diag=0) &&
    (decide (need&&&union=need) ||
      strictNat (planeDerivedTwinsFast p f width tr) fun e=>
      strictNat (planeBoolProductFast e union width tr) fun eu=>
      strictNat (cachedBitRoute e tr) fun et=>
      decide (need&&&planeBoolProductFast eu et width tr=need)) &&
    decide (Start&&&spreadOr width 8 need=Start)




theorem compactAutoFastRectCheck_eq {PC QC D U R Start width s diag asc:ℕ} {rs:Route} {tr:BitRoute}
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    compactAutoFastRectCheck PC QC D U R Start width s diag asc rs tr=
      compactAutoCachedTransposeCheck PC QC D U R Start width s diag asc rs tr := by
  simp only [compactAutoFastRectCheck,compactAutoCachedTransposeCheck,strictNat_eq,
    planeRectFast_eq _ _ _ _ ht,planeVertexRouteFast_eq _ _ _ _ ht,
    planeCutMasksFastCheck_eq _ _ _ _ _ _ _ ht,planeDerivedTwinsFast_eq _ _ _ _ ht,
    planeBoolProductFast_eq _ _ _ _ ht]

def GlobalAutoBatch.checkFastRect {h:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (count:ℕ):Bool :=
  B.pRuns.idsValid count && B.qRuns.idsValid count &&
  decide (B.pRuns.size=B.width) && decide (B.qRuns.size=B.width) &&
  coordTransposeCheck B.logWidth 8 B.coords &&
  B.qRoute.all (planeStageValid B.width) &&
  compactAutoFastRectCheck (B.pc t) (B.qc t) B.d B.u B.reverse
    B.pRuns.starts B.width 7 M.diag M.asc B.vertexRoute M.tr

theorem GlobalAutoBatch.checkFastRect_sound {h count:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (hc:B.checkFastRect M t count=true):B.checkCached M t count=true := by
  simpa only [checkFastRect,checkCached,compactAutoFastRectCheck_eq M.tr_ok] using hc

def GlobalAutoBatch.proofFastRect {h count:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (hc:B.checkFastRect M t count=true):GlobalBatchProof (t.table count) :=
  B.proofCached M t hCapacity hCount (B.checkFastRect_sound M t hc)

#print axioms GlobalAutoBatch.proofFastRect

end SelectionProjection.Certificate.WideGeneral
