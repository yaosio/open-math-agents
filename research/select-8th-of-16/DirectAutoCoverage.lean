import AutoCoverageFast
namespace SelectionProjection.Certificate.WideGeneral

theorem planeTwinBadAux_diagonal {P width l:ℕ} (hl:l<width) (i:Fin 16)
    (zs:List (Fin 16)):
    (planeTwinBadAux P width zs).testBit (width*(16*i.val+i.val)+l)=false := by
  induction zs with
  | nil=>simp [planeTwinBadAux]
  | cons z zs ih=>
    simp [planeTwinBadAux,Nat.testBit_or,planeDiffMask_bit hl,ih]

theorem planeDerivedTwins_diagonal {P F width l:ℕ} (hl:l<width) (i:Fin 16)
    (h:F.testBit (width*i.val+l)=true):
    (planeDerivedTwins P F width).testBit (width*(16*i.val+i.val)+l)=true := by
  simp [planeDerivedTwins,Nat.testBit_xor,Nat.testBit_and,planeRect_bit hl,h,
    planeTwinBadAux_diagonal hl i]

theorem directCoverage_expands {P F U Start width:ℕ}
    (hw:0<width) (hs:Start<2^width)
    (h:let need:=planeIncomparable P F width&&&repeatWord Start width 8
       need&&&U=need):
    let need:=planeIncomparable P F width&&&repeatWord Start width 8
    need&&&planeExpandTwinCoverage (planeDerivedTwins P F width) U width=need := by
  dsimp only at h ⊢
  rw [and_eq_left_iff_bits] at h ⊢
  intro idx hn
  have hU:=h idx hn
  simp only [Nat.testBit_and,Bool.and_eq_true] at hn
  have hb:=hn.2
  rw [repeatWord_bit hs] at hb
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
  let l:=idx%width
  let i:Fin 16:=⟨idx/width/16,by
    have hdiv:idx/width<256:=by
      rw [Nat.div_lt_iff_lt_mul hw];simpa [Nat.mul_comm] using hb.1
    omega⟩
  let j:Fin 16:=⟨idx/width%16,by omega⟩
  have hl:l<width:=Nat.mod_lt _ hw
  have hi:idx=width*(16*i.val+j.val)+l:=by
    dsimp [i,j,l]
    rw [Nat.div_add_mod, Nat.div_add_mod]
  rw [hi] at hU
  have hF:=hn.1
  rw [hi] at hF
  simp only [planeIncomparable,Nat.testBit_and,Bool.and_eq_true,planeRect_bit hl] at hF
  have hiE:=planeDerivedTwins_diagonal (P:=P) hl i hF.1.1
  have hjE:=planeDerivedTwins_diagonal (P:=P) hl j hF.1.2
  have hjEt:(planeTranspose (planeDerivedTwins P F width) width).testBit
      (width*(16*j.val+j.val)+l)=true:=by
    have hr:=congrArg (fun z:ℕ=>z.testBit (16*j.val+j.val))
      (planeTranspose_extract (W:=planeDerivedTwins P F width) hl)
    have ht:=transposeWord16_bit (planeWord (planeDerivedTwins P F width) width l 256) j j
    change (transposeWord16 (planeWord (planeDerivedTwins P F width) width l 256)).testBit
       (16*j.val+j.val)=(planeWord (planeDerivedTwins P F width) width l 256).testBit
       (16*j.val+j.val) at ht
    rw [ht] at hr
    have hh:16*j.val+j.val<256:=by have:=j.isLt;omega
    simpa [planeWord_bit,hh,hjE] using hr
  rw [hi,planeExpandTwinCoverage]
  apply (planeBoolProduct_bit hl i j).mpr
  exact ⟨j,(planeBoolProduct_bit hl i j).mpr ⟨i,hiE,hU⟩,hjEt⟩

#print axioms directCoverage_expands

def compactAutoDirectCheck (PC QC D U R Start width s:ℕ) (rs:Route):Bool :=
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
  strictNat (planeSegmentUnion (pc>>>(width*144)) (c|||planeTranspose c width) width s) fun union=>
  strictNat (planeIncomparable p f width&&&repeatWord Start width 8) fun need=>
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
    (decide (need&&&union=need) ||
      strictNat (planeDerivedTwins p f width) fun e=>
      strictNat (planeBoolProduct e union width) fun eu=>
      strictNat (planeTranspose e width) fun et=>
      decide (need&&&planeBoolProduct eu et width=need)) &&
    decide (Start&&&spreadOr width 8 need=Start)

theorem compactAutoDirectCheck_sound {PC QC D U R Start width s:ℕ} {rs:Route}
    (hw:0<width)
    (h:compactAutoDirectCheck PC QC D U R Start width s rs=true):
    compactAutoCutBatchCheck PC QC D U R Start width s rs=true := by
  simp only [compactAutoDirectCheck,strictNat_eq,Bool.and_eq_true,and_assoc] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,href,h20,h21,h22,h23,h24,h25⟩:=h
  simp only [compactAutoCutBatchCheck,compactAutoS,compactAutoJ,compactAutoBatchCheck,
    compactAutoC,compactAutoE,compactStrictFullBatchCheck,compactStrictCheck,
    compactParentBatchCheck,planeParentCoverageCheck,planeExpandTwinCoverage,
    strictNat_eq,Bool.and_eq_true,and_assoc]
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,?_,
    h20,h21,h22,?_,h23,?_,?_,h25⟩
  · exact maxCoverage_fused_of_ref rfl href
  · rw [planeDerivedTwins_active]
    simp
  · exact planeDerivedTwins_valid _ _ _
  · rw [Bool.or_eq_true] at h24
    rcases h24 with h24|h24
    · apply decide_eq_true
      exact directCoverage_expands hw (of_decide_eq_true h20) (of_decide_eq_true h24)
    · exact h24

def GlobalAutoBatch.checkDirect {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h) (count:ℕ):Bool :=
  B.pRuns.idsValid count && B.qRuns.idsValid count &&
  decide (B.pRuns.size=B.width) && decide (B.qRuns.size=B.width) &&
  coordTransposeCheck B.logWidth 8 B.coords &&
  B.qRoute.all (planeStageValid B.width) &&
  compactAutoDirectCheck (B.pc t) (B.qc t) B.d B.u B.reverse
    B.pRuns.starts B.width 7 B.vertexRoute

theorem GlobalAutoBatch.checkDirect_sound {h count:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (hc:B.checkDirect t count=true):B.check t count=true := by
  simp only [checkDirect,Bool.and_eq_true,and_assoc] at hc
  rcases hc with ⟨a,b,c,d,e,f,g⟩
  simp only [check,Bool.and_eq_true,and_assoc]
  exact ⟨a,b,c,d,e,f,compactAutoDirectCheck_sound (by exact Nat.two_pow_pos _) g⟩

def GlobalAutoBatch.proofDirect {h count:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (hc:B.checkDirect t count=true):GlobalBatchProof (t.table count) :=
  B.proof t hCapacity hCount (B.checkDirect_sound t hc)

#print axioms GlobalAutoBatch.proofDirect
end SelectionProjection.Certificate.WideGeneral
