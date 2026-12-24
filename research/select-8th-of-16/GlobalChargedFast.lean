import GlobalChargedBatch
namespace SelectionProjection.Certificate.WideGeneral
def compactChargedFastCheck (PC QC D U R Start width s:ℕ) (rs:Route):Bool :=
  strictNat PC fun pc=>
  strictNat QC fun qc=>
  strictNat D fun d=>
  strictNat U fun u=>
  strictNat R fun r=>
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
  strictNat (planeAddAux xc yc width 0 5).1 fun charge=>
  strictNat (planeAddAux b (planeConst width 5 1) width 0 5).1 fun bNext=>
  strictNat ((w&&&planeRect kept kept width|||planeChargedExtras d u kept x y width)&&&
    (planeFull width 256^^^planeDiagMask width)) fun c=>
  strictNat (planeSegmentUnion (pc>>>(width*144)) (c|||planeTranspose c width) width s) fun union=>
  strictNat (planeIncomparable p f width&&&repeatWord Start width 8) fun need=>
  strictNat (planeAddAux dc uc width 0 5).1 fun du=>
  strictNat (planeAddAux j rk width 0 5).1 fun sum=>
  strictNat (planeAddAux sum (planeConst width 5 1) width 0 5).1 fun next=>
  strictNat (planeAddAux qb charge width 0 5).1 fun budgetSum=>
  strictNat (planeAddAux budgetSum (planeConst width 5 2) width 0 5).1 fun budgetNext=>
    decide (r<2^width) &&
    planeLessAllCheck n (planeConst width 5 17) width 5 (planeFullMask width) &&
    planeLessAllCheck m (planeConst width 5 17) width 5 (planeFullMask width) &&
    planeLessAllCheck (qc>>>(width*144)) (pc>>>(width*144)) width 32 (planeFullMask width) &&
    planeAddCheck j rk sum width 5 &&
    planeAddCheck sum (planeConst width 5 1) next width 5 &&
    planeEqMasked m next r width 3 &&
    planeEqMasked j rk (planeFullMask width^^^r) width 3 &&
    planeAddCheck xc yc charge width 5 &&
    planeLessAllCheck charge bNext width 5 (planeFullMask width) &&
    planeAddCheck b (planeConst width 5 1) bNext width 5 &&
    planeAddCheck qb charge budgetSum width 5 &&
    planeAddCheck budgetSum (planeConst width 5 2) budgetNext width 5 &&
    planeLessAllCheck b budgetNext width 5 (planeFullMask width) &&
    planeCutMasksCheck p f d u kept width &&
    decide (p&&&planeAscendingMask width=p) &&
    decide (q&&&planeDiagMask width=0) &&
    planeAddCheck dc uc du width 5 &&
    planeAddCheck du m n width 5 &&
    planeAddCheck dc j k width 5 &&
    planeLessAllCheck j m width 5 (planeFullMask width) &&
    rs.all (planeVertexValid width) &&
    planeRefCheck p kept w width &&
    decide (Start<2^width) &&
    planeLessAllCheck n (planeConst width 5 17) width 5 Start &&
    planeLessAllCheck 0 b width 5 Start &&
    decide (union&&&planeDiagMask width=0) &&
    (decide (need&&&union=need) ||
      strictNat (planeDerivedTwins p f width) fun e=>
      strictNat (planeBoolProduct e union width) fun eu=>
      strictNat (planeTranspose e width) fun et=>
      decide (need&&&planeBoolProduct eu et width=need)) &&
    decide (Start&&&spreadOr width 8 need=Start)


theorem compactChargedFastCheck_sound {PC QC D U R Start width s:ℕ} {rs:Route}
    (hw:0<width)
    (h:compactChargedFastCheck PC QC D U R Start width s rs=true):
    let S:=compactAutoS PC D U width
    let J:=compactAutoJ PC D width
    let C:=compactChargedC PC QC D U S R width rs
    compactChargedCheck PC QC D U S R J width rs=true ∧
      compactParentBatchCheck PC C (compactAutoE PC width) Start width s=true := by
  simp only [compactChargedFastCheck,strictNat_eq,Bool.and_eq_true,and_assoc] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29⟩:=h
  simp only [compactAutoS,compactAutoJ,compactChargedC,compactAutoE,
    compactChargedCheck,compactParentBatchCheck,planeParentCoverageCheck,planeExpandTwinCoverage,
    strictNat_eq,Bool.and_eq_true,and_assoc]
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,
    h24,h25,h26,?_,h27,?_,?_,h29⟩
  · rw [planeDerivedTwins_active];simp
  · exact planeDerivedTwins_valid _ _ _
  · rw [Bool.or_eq_true] at h28
    rcases h28 with h|h
    · apply decide_eq_true
      exact directCoverage_expands hw (of_decide_eq_true h24) (of_decide_eq_true h)
    · exact h

def GlobalAutoBatch.checkChargedFast {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h) (count:ℕ):Bool :=
  B.pRuns.idsValid count && B.qRuns.idsValid count &&
  decide (B.pRuns.size=B.width) && decide (B.qRuns.size=B.width) &&
  coordTransposeCheck B.logWidth 8 B.coords &&
  B.qRoute.all (planeStageValid B.width) &&
  compactChargedFastCheck (B.pc t) (B.qc t) B.d B.u B.reverse
    B.pRuns.starts B.width 7 B.vertexRoute

theorem GlobalAutoBatch.checkChargedFast_sound {h count:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (hc:B.checkChargedFast t count=true):B.checkCharged t count=true := by
  simp only [checkChargedFast,Bool.and_eq_true,and_assoc] at hc
  rcases hc with ⟨a,b,c,d,e,f,g⟩
  simp only [checkCharged,strictNat_eq,Bool.and_eq_true,and_assoc]
  obtain ⟨hh,hp⟩:=compactChargedFastCheck_sound (by exact Nat.two_pow_pos _) g
  exact ⟨a,b,c,d,e,f,hh,hp⟩

def GlobalAutoBatch.proofChargedFast {h count:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (hc:B.checkChargedFast t count=true):GlobalBatchProof (t.table count) :=
  B.proofCharged t hCapacity hCount (B.checkChargedFast_sound t hc)

#print axioms GlobalAutoBatch.proofChargedFast

end SelectionProjection.Certificate.WideGeneral
