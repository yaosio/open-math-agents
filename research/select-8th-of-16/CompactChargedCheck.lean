import CompactChargedLinked
namespace SelectionProjection.Certificate.WideGeneral

def compactChargedC (PC QC D U S R width:ℕ) (rs:Route):ℕ :=
  strictNat (planeUpperDecode PC width) fun p=>
  strictNat (planeRange16 (planeField PC width 120 5) width) fun f=>
  strictNat (planeRange16 (planeField QC width 120 5) width) fun t=>
  strictNat (planeOrient (planeUpperDecode QC width) R width) fun q=>
  strictNat (planeVertexRoute (q|||planeDiag t width) width rs) fun w=>
  strictNat (planeChargedX p f D U width) fun x=>
  strictNat (planeChargedY p f D U width) fun y=>
  (w&&&planeRect S S width|||planeChargedExtras D U S x y width)&&&
    (planeFull width 256^^^planeDiagMask width)

theorem compactChargedC_subset {PC QC D U S R width l:ℕ} {rs:Route} {i:ℕ}
    (h:(planeWord (compactChargedC PC QC D U S R width rs) width l 256).testBit i=true):
    (planeWord (planeVertexRoute (planeOrient (planeUpperDecode QC width) R width|||
      planeDiag (planeRange16 (planeField QC width 120 5) width) width) width rs&&&
      planeRect S S width|||planeChargedExtras D U S
      (planeChargedX (planeUpperDecode PC width) (planeRange16 (planeField PC width 120 5) width) D U width)
      (planeChargedY (planeUpperDecode PC width) (planeRange16 (planeField PC width 120 5) width) D U width) width) width l 256).testBit i=true := by
  simp only [compactChargedC,strictNat_eq,planeWord_and,Nat.testBit_and,Bool.and_eq_true] at h
  exact h.1

def compactChargedCheck (PC QC D U S R J width:ℕ) (rs:Route):Bool :=
  strictNat PC fun pc=>
  strictNat QC fun qc=>
  strictNat D fun d=>
  strictNat U fun u=>
  strictNat S fun s=>
  strictNat R fun r=>
  strictNat J fun j=>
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
  strictNat (planeAddAux dc uc width 0 5).1 fun du=>
  strictNat (planeAddAux j rk width 0 5).1 fun sum=>
  strictNat (planeAddAux sum (planeConst width 5 1) width 0 5).1 fun next=>
  strictNat (planeRange16 n width) fun f=>
  strictNat (planeChargedX p f d u width) fun x=>
  strictNat (planeChargedY p f d u width) fun y=>
  strictNat (planePop x width 16) fun xc=>
  strictNat (planePop y width 16) fun yc=>
  strictNat (planeAddAux xc yc width 0 5).1 fun charge=>
  strictNat (planeAddAux b (planeConst width 5 1) width 0 5).1 fun bNext=>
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
    planeCutMasksCheck p (planeRange16 n width) d u s width &&
    decide (p&&&planeAscendingMask width=p) &&
    decide (q&&&planeDiagMask width=0) &&
    planeAddCheck dc uc du width 5 &&
    planeAddCheck du m n width 5 &&
    planeAddCheck dc j k width 5 &&
    planeLessAllCheck j m width 5 (planeFullMask width) &&
    rs.all (planeVertexValid width) &&
    planeRefCheck p s (planeVertexRoute (q|||planeDiag (planeRange16 m width) width) width rs) width

theorem compactChargedCheck_sound {T:CompactClaimTable}
    {PC QC D U S R J width l pid qid:ℕ} {rs:Route}
    (hl:l<width)
    (hp:planeWord PC width l 256=T.record pid)
    (hq:planeWord QC width l 256=T.record qid)
    (hpid:pid<2^32) (hqid:qid<2^32)
    (h:compactChargedCheck PC QC D U S R J width rs=true):
    qid<pid ∧ ((T.claim qid).Sound→∀ i j:Fin (T.claim pid).n,i≠j→
      (planeWord (compactChargedC PC QC D U S R width rs) width l 256).testBit (16*i.val+j.val)=true→
      ∀ a t:Tree (T.claim pid).n,¬selectsWithin (.cmp i j a t)
        (rel (wordMatrix (T.claim pid).n (T.claim pid).word))
        (T.claim pid).k (T.claim pid).b) := by
  simp only [compactChargedCheck,strictNat_eq] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨hR,hn,hm,hEarlier,hRankAdd,hRankNext,hRankRev,hRankFwd,
    hCharge,hCB,hCBadd,hBudgetSum,hBudgetNext,hBudgetLess,hCut,hAsc,hDiag,hDU,hSize,hRank,hLess,hRoute,hFuse⟩:=h
  have hpn:=compactSizeBound hl hp hn
  have hqn:=compactSizeBound hl hq hm
  obtain ⟨he,hproof⟩:=planeCompactChargedGroup_sound hl hR hp hq hpid hqid hpn hqn
    rfl rfl rfl rfl rfl rfl rfl rfl hEarlier hRankAdd hRankNext hRankRev hRankFwd
    hCharge hCB hCBadd hBudgetSum hBudgetNext hBudgetLess hDU hSize hRank hLess hCut hAsc hDiag hRoute hFuse
  refine ⟨he,fun hs i j hne hc=>?_⟩
  exact hproof hs i j hne (compactChargedC_subset hc)


#print axioms compactChargedCheck_sound
end SelectionProjection.Certificate.WideGeneral
