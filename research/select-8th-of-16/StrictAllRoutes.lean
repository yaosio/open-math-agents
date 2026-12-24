import BlockLocalGather
namespace SelectionProjection.Certificate.WideGeneral

/-- Force swap inputs and the shared XOR term before either is reused. -/
def swapStrict (w mask d:ℕ):ℕ :=
  strictNat w fun w =>
  strictNat mask fun m =>
  strictNat (((w >>> d) ^^^ w) &&& m) fun t =>
  w ^^^ t ^^^ (t <<< d)

theorem swapStrict_eq (w mask d:ℕ):swapStrict w mask d=swapMasked w mask d := by
  simp [swapStrict,strictNat_eq,swapMasked]

def coordRouteStrict (W t:ℕ):Route→ℕ
  | []=>W
  | (a,b)::rs=>swapStrict (coordRouteStrict W t rs) (idxMask t a b) (2^b-2^a)

theorem coordRouteStrict_eq (W t:ℕ) (rs:Route):
    coordRouteStrict W t rs=coordRouteWord W t rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>rcases r; simp [coordRouteStrict,swapStrict_eq,ih,coordRouteWord,idxSwap]

def laneRouteStrict (W width k:ℕ):Route→ℕ
  | []=>W
  | (d,M)::rs=>swapStrict (laneRouteStrict W width k rs) (repeatWordStrict M width k) d

theorem laneRouteStrict_eq (W width k:ℕ) (rs:Route):
    laneRouteStrict W width k rs=planeRoute W width k rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>rcases r; simp [laneRouteStrict,swapStrict_eq,repeatWordStrict_eq,ih,planeRoute,planeStage]

def bitRouteStrict (W:ℕ):BitRoute→ℕ
  | []=>W
  | (d,M)::rs=>swapStrict (bitRouteStrict W rs) M d

theorem bitRouteStrict_eq (W:ℕ) (rs:BitRoute):
    bitRouteStrict W rs=cachedBitRoute W rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>rcases r; simp [bitRouteStrict,swapStrict_eq,ih,cachedBitRoute,strictNat_eq]

def vertexRouteStrict (W width:ℕ):Route→ℕ
  | []=>W
  | (d,S)::rs=>
      strictNat (planeFull width 16) fun F=>
      swapStrict
        (swapStrict (vertexRouteStrict W width rs) (planeRect F S width) (d*width))
        (planeRect S F width) (16*d*width)

theorem vertexRouteStrict_eq (W width:ℕ) (rs:Route):
    vertexRouteStrict W width rs=planeVertexRoute W width rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>rcases r; simp [vertexRouteStrict,swapStrict_eq,strictNat_eq,ih,planeVertexRoute,planeVertexStage]

def orientStrict (W R width:ℕ) (tr:BitRoute):ℕ :=
  strictNat (repeatWordStrict R width 8) fun M=>
  (W&&&(planeFull width 256^^^M))|||((bitRouteStrict W tr)&&&M)

theorem orientStrict_eq (W R width:ℕ) (tr:BitRoute):
  orientStrict W R width tr=cachedOrient W R width tr := by
  simp [orientStrict,cachedOrient,strictNat_eq,repeatWordStrict_eq,bitRouteStrict_eq]

def compactAutoStrictRouteCheck (PC QC D U R Start width s diag asc:ℕ) (rs:Route) (tr:BitRoute):Bool :=
  strictNat PC fun pc=>
  strictNat QC fun qc=>
  strictNat D fun d=>
  strictNat U fun u=>
  strictNat R fun r=>
  strictNat diag fun diag=>
  strictNat asc fun asc=>
  strictNat (planeUpperDecode pc width) fun p=>
  strictNat (orientStrict (planeUpperDecode qc width) r width tr) fun q=>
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
  strictNat (planeRect f f width) fun ff=>
  strictNat (planeRect kept kept width) fun kk=>
  strictNat (planeAddAuxStrict k (planeFull width 5^^^dc) width (planeFullMask width) 5).1 fun j=>
  strictNat (vertexRouteStrict (q|||(planeRect t t width&&&diag)) width rs) fun w=>
  strictNat (((w&&&kk)|||(ff^^^(ff&&&kk)))&&&(ff^^^(ff&&&diag))) fun c=>
  strictNat (planeSegmentUnion (pc>>>(width*144)) (c|||bitRouteStrict c tr) width s) fun union=>
  strictNat ((ff&&&(planeFull width 256^^^(p|||bitRouteStrict p tr|||(ff&&&diag))))&&&repeatWordStrict Start width 8) fun need=>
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
    decide (((p&&&kk)|||(kk&&&diag))&&&w=((p&&&kk)|||(kk&&&diag))) &&
    decide (Start<2^width) &&
    planeLessAllCheck n (planeConst width 5 17) width 5 Start &&
    planeLessAllCheck 0 b width 5 Start &&
    decide (union&&&diag=0) &&
    (decide (need&&&union=need) ||
      strictNat (planeDerivedTwins p f width) fun e=>
      strictNat (planeBoolProduct e union width) fun eu=>
      strictNat (bitRouteStrict e tr) fun et=>
      decide (need&&&planeBoolProduct eu et width=need)) &&
    decide (Start&&&spreadOr width 8 need=Start)




theorem compactAutoStrictRouteCheck_eq (PC QC D U R Start width s diag asc:ℕ) (rs:Route) (tr:BitRoute):
    compactAutoStrictRouteCheck PC QC D U R Start width s diag asc rs tr=
      compactAutoSharedRectCheck PC QC D U R Start width s diag asc rs tr := by
  simp only [compactAutoStrictRouteCheck,compactAutoSharedRectCheck,strictNat_eq,
    bitRouteStrict_eq,vertexRouteStrict_eq,orientStrict_eq,repeatWordStrict_eq]

def GlobalAutoBatch.pcRouteStrict {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (g:BlockRunTree):ℕ :=
  strictNat (g.packFast t) fun v=>coordRouteStrict v (B.logWidth+8) B.coords

def GlobalAutoBatch.qcRouteStrict {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (g:BlockRunTree):ℕ :=
  strictNat (g.packFast t) fun v=>
  strictNat (coordRouteStrict v (B.logWidth+8) B.coords) fun w=>
    laneRouteStrict w B.width 8 B.qRoute

theorem GlobalAutoBatch.pcRouteStrict_eq {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h) (g:BlockRunTree):
    B.pcRouteStrict t g=B.pcBlock t g := by simp [pcRouteStrict,pcBlock,strictNat_eq,coordRouteStrict_eq]

theorem GlobalAutoBatch.qcRouteStrict_eq {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h) (g:BlockRunTree):
    B.qcRouteStrict t g=B.qcBlock t g := by simp [qcRouteStrict,qcBlock,strictNat_eq,coordRouteStrict_eq,laneRouteStrict_eq]

def GlobalAutoBatch.checkRoutesStrict {h:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (count:ℕ) (pg qg:BlockRunTree):Bool :=
  B.pRuns.idsValid count && B.qRuns.idsValid count &&
  decide (B.pRuns.size=B.width) && decide (B.qRuns.size=B.width) &&
  coordTransposeCheck B.logWidth 8 B.coords &&
  B.qRoute.all (planeStageValid B.width) &&
  compactAutoStrictRouteCheck (B.pcRouteStrict t pg) (B.qcRouteStrict t qg) B.d B.u B.reverse
    B.pRuns.starts B.width 7 M.diag M.asc B.vertexRoute M.tr

theorem GlobalAutoBatch.checkRoutesStrict_sound {h count:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (pg qg:BlockRunTree)
    (hc:B.checkRoutesStrict M t count pg qg=true):B.checkBlock M t count pg qg=true := by
  simpa only [checkRoutesStrict,checkBlock,compactAutoStrictRouteCheck_eq,pcRouteStrict_eq,qcRouteStrict_eq] using hc

def GlobalAutoBatch.proofRoutesStrict {h count:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (pg qg:BlockRunTree) (hp:pg.runs=B.pRuns) (hq:qg.runs=B.qRuns)
    (hc:B.checkRoutesStrict M t count pg qg=true):GlobalBatchProof (t.table count) :=
  B.proofBlock M t hCapacity hCount pg qg hp hq (B.checkRoutesStrict_sound M t pg qg hc)

#print axioms GlobalAutoBatch.proofRoutesStrict
end SelectionProjection.Certificate.WideGeneral
