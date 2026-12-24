import FastScalarOps
namespace SelectionProjection.Certificate.WideGeneral
def compactAutoStrictScalarCheck (PC QC D U R Start width s diag asc:ℕ) (rs:Route) (tr:BitRoute):Bool :=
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
  strictNat (planePopStrict d width 16) fun dc=>
  strictNat (planePopStrict u width 16) fun uc=>
  strictNat (planeRange16Fast n width) fun f=>
  strictNat (planeRange16Fast m width) fun t=>
  strictNat (f^^^(f&&&(d|||u))) fun kept=>
  strictNat (planeAddAuxStrict k (planeFull width 5^^^dc) width (planeFullMask width) 5).1 fun j=>
  strictNat (planeVertexRoute (q|||(planeRect t t width&&&diag)) width rs) fun w=>
  strictNat (((w&&&planeRect kept kept width)|||(planeRect f f width^^^(planeRect f f width&&&planeRect kept kept width)))&&&(planeRect f f width^^^(planeRect f f width&&&diag))) fun c=>
  strictNat (planeSegmentUnion (pc>>>(width*144)) (c|||cachedBitRoute c tr) width s) fun union=>
  strictNat ((planeRect f f width&&&(planeFull width 256^^^(p|||cachedBitRoute p tr|||(planeRect f f width&&&diag))))&&&repeatWord Start width 8) fun need=>
  strictNat (planeAddAuxStrict dc uc width 0 5).1 fun du=>
  strictNat (planeAddAuxStrict j rk width 0 5).1 fun sum=>
  strictNat (planeAddAuxStrict sum (planeConst width 5 1) width 0 5).1 fun next=>
  strictNat (planeAddAuxStrict qb (planeConst width 5 2) width 0 5).1 fun budgetNext=>
    decide (r<2^width) &&
    planeLessAllCheck n (planeConst width 5 17) width 5 (planeFullMask width) &&
    planeLessAllCheck m (planeConst width 5 17) width 5 (planeFullMask width) &&
    planeLessAllCheck (qc>>>(width*144)) (pc>>>(width*144)) width 32 (planeFullMask width) &&
    planeAddStrictCheck j rk sum width 5 &&
    planeAddStrictCheck sum (planeConst width 5 1) next width 5 &&
    planeEqMasked m next r width 3 &&
    planeEqMasked j rk (planeFullMask width^^^r) width 3 &&
    planeAddStrictCheck qb (planeConst width 5 2) budgetNext width 5 &&
    planeLessAllCheck b budgetNext width 5 (planeFullMask width) &&
    planeCutMasksCheck p f d u kept width &&
    decide (p&&&asc=p) &&
    decide (q&&&diag=0) &&
    planeAddStrictCheck dc uc du width 5 &&
    planeAddStrictCheck du m n width 5 &&
    planeAddStrictCheck dc j k width 5 &&
    planeLessAllCheck j m width 5 (planeFullMask width) &&
    rs.all (planeVertexValid width) &&
    decide (((p&&&planeRect kept kept width)|||(planeRect kept kept width&&&diag))&&&w=((p&&&planeRect kept kept width)|||(planeRect kept kept width&&&diag))) &&
    decide (Start<2^width) &&
    planeLessAllCheck n (planeConst width 5 17) width 5 Start &&
    planeLessAllCheck 0 b width 5 Start &&
    decide (union&&&diag=0) &&
    (decide (need&&&union=need) ||
      strictNat (planeDerivedTwins p f width) fun e=>
      strictNat (planeBoolProduct e union width) fun eu=>
      strictNat (cachedBitRoute e tr) fun et=>
      decide (need&&&planeBoolProduct eu et width=need)) &&
    decide (Start&&&spreadOr width 8 need=Start)




theorem compactAutoStrictScalarCheck_eq (PC QC D U R Start width s diag asc:ℕ) (rs:Route) (tr:BitRoute):
    compactAutoStrictScalarCheck PC QC D U R Start width s diag asc rs tr=
      compactAutoCachedTransposeCheck PC QC D U R Start width s diag asc rs tr := by
  simp only [compactAutoStrictScalarCheck,compactAutoCachedTransposeCheck,planeAddAuxStrict_eq,planeAddStrictCheck_eq,planePopStrict_eq]

def GlobalAutoBatch.checkStrictScalar {h:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (count:ℕ):Bool :=
  B.pRuns.idsValid count && B.qRuns.idsValid count &&
  decide (B.pRuns.size=B.width) && decide (B.qRuns.size=B.width) &&
  coordTransposeCheck B.logWidth 8 B.coords &&
  B.qRoute.all (planeStageValid B.width) &&
  compactAutoStrictScalarCheck (B.pc t) (B.qc t) B.d B.u B.reverse
    B.pRuns.starts B.width 7 M.diag M.asc B.vertexRoute M.tr

theorem GlobalAutoBatch.checkStrictScalar_sound {h count:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (hc:B.checkStrictScalar M t count=true):B.checkCached M t count=true := by
  simpa only [checkStrictScalar,checkCached,compactAutoStrictScalarCheck_eq] using hc

def GlobalAutoBatch.proofStrictScalar {h count:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (hc:B.checkStrictScalar M t count=true):GlobalBatchProof (t.table count) :=
  B.proofCached M t hCapacity hCount (B.checkStrictScalar_sound M t hc)

#print axioms GlobalAutoBatch.proofStrictScalar

end SelectionProjection.Certificate.WideGeneral
