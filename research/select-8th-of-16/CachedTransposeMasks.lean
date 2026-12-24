import DirectFastMasks
namespace SelectionProjection.Certificate.WideGeneral

def cachedBitRoute (W:ℕ):BitRoute→ℕ
  | []=>W
  | (d,M)::rs=>strictNat M fun m=>swapMasked (cachedBitRoute W rs) m d

theorem cachedBitRoute_eq (W:ℕ) (rs:BitRoute):
    cachedBitRoute W rs=bitRouteWord W rs:=by
  induction rs with
  | nil=>rfl
  | cons p rs ih=>rcases p; simp [cachedBitRoute,bitRouteWord,strictNat_eq,ih]

def cachedOrient (W R width:ℕ) (tr:BitRoute):ℕ :=
  strictNat (repeatWord R width 8) fun M=>
  (W&&&(planeFull width 256^^^M))|||((cachedBitRoute W tr)&&&M)

theorem planeBitRoute_cached (W width:ℕ) (rs:BitRoute):
    bitRouteWord W (rs.map fun p=>(p.1*width,planeConst width 256 p.2))
      =planeBitRoute W width rs := by
  induction rs with
  | nil=>rfl
  | cons a rs ih=>rcases a with ⟨d,m⟩;simp [bitRouteWord,planeBitRoute,ih]

theorem cachedTranspose_eq (W width:ℕ) (tr:BitRoute)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    cachedBitRoute W tr=planeTranspose W width := by rw [cachedBitRoute_eq,ht,planeBitRoute_cached,planeTranspose]

theorem cachedOrient_eq (W R width:ℕ) (tr:BitRoute)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    cachedOrient W R width tr=planeOrient W R width := by
  simp only [cachedOrient,strictNat_eq,cachedTranspose_eq W width tr ht,planeOrient]

structure CachedBatchMasks (width:ℕ) extends BatchMasks width where
  tr:BitRoute
  tr_ok:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)

def compactAutoCachedTransposeCheck (PC QC D U R Start width s diag asc:ℕ) (rs:Route) (tr:BitRoute):Bool :=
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
  strictNat (planeVertexRoute (q|||(planeRect t t width&&&diag)) width rs) fun w=>
  strictNat (((w&&&planeRect kept kept width)|||(planeRect f f width^^^(planeRect f f width&&&planeRect kept kept width)))&&&(planeRect f f width^^^(planeRect f f width&&&diag))) fun c=>
  strictNat (planeSegmentUnion (pc>>>(width*144)) (c|||cachedBitRoute c tr) width s) fun union=>
  strictNat ((planeRect f f width&&&(planeFull width 256^^^(p|||cachedBitRoute p tr|||(planeRect f f width&&&diag))))&&&repeatWord Start width 8) fun need=>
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
    planeCutMasksCheck p f d u kept width &&
    decide (p&&&asc=p) &&
    decide (q&&&diag=0) &&
    planeAddCheck dc uc du width 5 &&
    planeAddCheck du m n width 5 &&
    planeAddCheck dc j k width 5 &&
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



theorem compactAutoCachedTransposeCheck_eq {PC QC D U R Start width s diag asc:ℕ} {rs:Route} {tr:BitRoute}
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    compactAutoCachedTransposeCheck PC QC D U R Start width s diag asc rs tr=
      compactAutoFastMasksCheck PC QC D U R Start width s diag asc rs := by
  simp only [compactAutoCachedTransposeCheck,compactAutoFastMasksCheck,strictNat_eq,
    cachedOrient_eq _ _ _ _ ht,cachedTranspose_eq _ _ _ ht]

def GlobalAutoBatch.checkCached {h:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (count:ℕ):Bool :=
  B.pRuns.idsValid count && B.qRuns.idsValid count &&
  decide (B.pRuns.size=B.width) && decide (B.qRuns.size=B.width) &&
  coordTransposeCheck B.logWidth 8 B.coords &&
  B.qRoute.all (planeStageValid B.width) &&
  compactAutoCachedTransposeCheck (B.pc t) (B.qc t) B.d B.u B.reverse
    B.pRuns.starts B.width 7 M.diag M.asc B.vertexRoute M.tr

theorem GlobalAutoBatch.checkCached_sound {h count:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (hc:B.checkCached M t count=true):B.checkMasks M.toBatchMasks t count=true := by
  simpa [checkCached,checkMasks,compactAutoCachedTransposeCheck_eq M.tr_ok] using hc

def GlobalAutoBatch.proofCached {h count:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (hc:B.checkCached M t count=true):GlobalBatchProof (t.table count) :=
  B.proofMasks M.toBatchMasks t hCapacity hCount (B.checkCached_sound M t hc)

#print axioms GlobalAutoBatch.proofCached

end SelectionProjection.Certificate.WideGeneral
