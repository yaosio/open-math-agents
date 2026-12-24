import GlobalAutoBatch
namespace SelectionProjection.Certificate.WideGeneral

/-- A maximal automatically derived coverage mask cannot introduce a
new retained comparison outside W. Therefore the retained-order
subset check already proves the fused group check. -/
theorem maxCoverage_fused_of_ref {P S Q T F W width:ℕ} {rs:Route}
    (hW:planeVertexRoute (Q|||planeDiag T width) width rs=W)
    (hRef:planeRefCheck P S W width=true):
    planeFusedZeroCheck P S Q T (planeMaxCoverage W S F width) width rs=true := by
  simp only [planeRefCheck,decide_eq_true_eq] at hRef
  simp only [planeFusedZeroCheck,decide_eq_true_eq,hW]
  rw [and_eq_left_iff_bits]
  intro i h
  have href:∀ j,((P&&&planeRect S S width)|||planeDiag S width).testBit j=true→W.testBit j=true:=
    (and_eq_left_iff_bits _ _).mp hRef
  simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨hP|hC,hS⟩|hD
  · exact href i (by simp [Nat.testBit_or,Nat.testBit_and,hP,hS])
  · simp only [planeMaxCoverage,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,hS,
      Bool.and_true] at hC
    cases hw:W.testBit i <;> cases ha:(planeRect F F width).testBit i <;>
      cases hd:(planeDiagMask width).testBit i <;> simp [hw,ha,hd] at hC ⊢
  · exact href i (by simp [Nat.testBit_or,hD])

theorem planeTwinBadAux_contains {P width:ℕ} {zs:List (Fin 16)} {z:Fin 16}
    (hz:z∈zs) {i:ℕ}
    (h:(planeDiffMask (planeColumn P width z.val) width|||
        planeDiffMask (planeRow P width z.val) width).testBit i=true):
    (planeTwinBadAux P width zs).testBit i=true := by
  induction zs with
  | nil=>simp at hz
  | cons a zs ih=>
    simp only [List.mem_cons] at hz
    rw [planeTwinBadAux,Nat.testBit_or,Bool.or_eq_true]
    rcases hz with rfl|hz
    · exact Or.inl h
    · exact Or.inr (ih hz)

theorem planeDerivedTwins_active (P F width:ℕ):
    planeDerivedTwins P F width&&&planeRect F F width=planeDerivedTwins P F width := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [planeDerivedTwins,Nat.testBit_and,Nat.testBit_xor]
  cases (planeRect F F width).testBit i <;> cases
    (planeTwinBadAux P width (List.finRange 16)).testBit i <;> decide

theorem planeDerivedTwins_valid (P F width:ℕ):
    planeTwinCheck P (planeDerivedTwins P F width) width=true := by
  unfold planeTwinCheck
  apply List.all_eq_true.mpr
  intro z hz
  rw [decide_eq_true_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_zero,Nat.testBit_and]
  cases h:(planeDiffMask (planeColumn P width z.val) width|||
    planeDiffMask (planeRow P width z.val) width).testBit i
  · simp
  · have hb:=planeTwinBadAux_contains (P:=P) (width:=width) hz h
    simp [planeDerivedTwins,Nat.testBit_xor,Nat.testBit_and,hb]

#print axioms planeDerivedTwins_valid

/-- Normalize the common geometry once, and use derived twin validity rather than rechecking. -/
def compactAutoFastCheck (PC QC D U R Start width s:ℕ) (rs:Route):Bool :=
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
  strictNat (planeMaxCoverage w kept f width) fun c=>
  strictNat (planeDerivedTwins p f width) fun e=>
  strictNat (planeSegmentUnion (pc>>>(width*144)) (c|||planeTranspose c width) width s) fun union=>
  strictNat (planeIncomparable p f width&&&repeatWord Start width 8) fun need=>
  strictNat (planeBoolProduct e union width) fun eu=>
  strictNat (planeTranspose e width) fun et=>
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
    decide (need&&&planeBoolProduct eu et width=need) &&
    decide (Start&&&spreadOr width 8 need=Start)

theorem compactAutoFastCheck_sound {PC QC D U R Start width s:ℕ} {rs:Route}
    (h:compactAutoFastCheck PC QC D U R Start width s rs=true):
    compactAutoCutBatchCheck PC QC D U R Start width s rs=true := by
  simp only [compactAutoFastCheck,strictNat_eq,Bool.and_eq_true,and_assoc] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,href,h20,h21,h22,h23,h24,h25⟩:=h
  simp only [compactAutoCutBatchCheck,compactAutoS,compactAutoJ,compactAutoBatchCheck,
    compactAutoC,compactAutoE,compactStrictFullBatchCheck,compactStrictCheck,
    compactParentBatchCheck,planeParentCoverageCheck,planeExpandTwinCoverage,
    strictNat_eq,Bool.and_eq_true,and_assoc]
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,?_,
    h20,h21,h22,?_,h23,?_,h24,h25⟩
  · exact maxCoverage_fused_of_ref rfl href
  · rw [planeDerivedTwins_active]
    simp
  · exact planeDerivedTwins_valid _ _ _

def GlobalAutoBatch.checkFast {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h) (count:ℕ):Bool :=
  B.pRuns.idsValid count && B.qRuns.idsValid count &&
  decide (B.pRuns.size=B.width) && decide (B.qRuns.size=B.width) &&
  coordTransposeCheck B.logWidth 8 B.coords &&
  B.qRoute.all (planeStageValid B.width) &&
  compactAutoFastCheck (B.pc t) (B.qc t) B.d B.u B.reverse
    B.pRuns.starts B.width 7 B.vertexRoute

theorem GlobalAutoBatch.checkFast_sound {h count:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (hc:B.checkFast t count=true):B.check t count=true := by
  simp only [checkFast,Bool.and_eq_true,and_assoc] at hc
  rcases hc with ⟨a,b,c,d,e,f,g⟩
  simp only [check,Bool.and_eq_true,and_assoc]
  exact ⟨a,b,c,d,e,f,compactAutoFastCheck_sound g⟩

def GlobalAutoBatch.proofFast {h count:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (hc:B.checkFast t count=true):GlobalBatchProof (t.table count) :=
  B.proof t hCapacity hCount (B.checkFast_sound t hc)

#print axioms GlobalAutoBatch.proofFast
end SelectionProjection.Certificate.WideGeneral
