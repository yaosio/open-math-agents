import CompactLinkedGroup
namespace SelectionProjection.Certificate.WideGeneral

/-- Force a Nat computation to weak-head normal form before using the
result repeatedly. This is ordinary kernel reduction, not compiler trust.
The match acts as a normalization boundary without including a duplicate
precomputed numeral in the source. -/
def strictNat {α:Type} (n:ℕ) (f:ℕ→α):α :=
  match n with
  | 0=>f 0
  | n+1=>f (n+1)

theorem strictNat_eq {α:Type} (n:ℕ) (f:ℕ→α):strictNat n f=f n := by
  cases n <;> rfl

def compactStrictCheck (PC QC D U S C R J width:ℕ) (rs:Route):Bool :=
  strictNat PC fun pc=>
  strictNat QC fun qc=>
  strictNat D fun d=>
  strictNat U fun u=>
  strictNat S fun s=>
  strictNat C fun c=>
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
    planeCutMasksCheck p (planeRange16 n width) d u s width &&
    decide (p&&&planeAscendingMask width=p) &&
    decide (q&&&planeDiagMask width=0) &&
    planeAddCheck dc uc du width 5 &&
    planeAddCheck du m n width 5 &&
    planeAddCheck dc j k width 5 &&
    planeLessAllCheck j m width 5 (planeFullMask width) &&
    rs.all (planeVertexValid width) &&
    planeFusedZeroCheck p s q (planeRange16 m width) c width rs

theorem compactStrictCheck_unfold (PC QC D U S C R J width:ℕ) (rs:Route):
    compactStrictCheck PC QC D U S C R J width rs =
    let p:=planeUpperDecode PC width
    let q:=planeOrient (planeUpperDecode QC width) R width
    let n:=planeField PC width 120 5
    let m:=planeField QC width 120 5
    let k:=planeField PC width 125 5
    let rk:=planeField QC width 125 5
    let b:=planeField PC width 130 5
    let qb:=planeField QC width 130 5
    let dc:=planePop D width 16
    let uc:=planePop U width 16
    let du:=(planeAddAux dc uc width 0 5).1
    let sum:=(planeAddAux J rk width 0 5).1
    let next:=(planeAddAux sum (planeConst width 5 1) width 0 5).1
    let budgetNext:=(planeAddAux qb (planeConst width 5 2) width 0 5).1
    decide (R<2^width) &&
    planeLessAllCheck n (planeConst width 5 17) width 5 (planeFullMask width) &&
    planeLessAllCheck m (planeConst width 5 17) width 5 (planeFullMask width) &&
    planeLessAllCheck (QC>>>(width*144)) (PC>>>(width*144)) width 32 (planeFullMask width) &&
    planeAddCheck J rk sum width 5 &&
    planeAddCheck sum (planeConst width 5 1) next width 5 &&
    planeEqMasked m next R width 3 &&
    planeEqMasked J rk (planeFullMask width^^^R) width 3 &&
    planeAddCheck qb (planeConst width 5 2) budgetNext width 5 &&
    planeLessAllCheck b budgetNext width 5 (planeFullMask width) &&
    planeCutMasksCheck p (planeRange16 n width) D U S width &&
    decide (p&&&planeAscendingMask width=p) &&
    decide (q&&&planeDiagMask width=0) &&
    planeAddCheck dc uc du width 5 &&
    planeAddCheck du m n width 5 &&
    planeAddCheck dc J k width 5 &&
    planeLessAllCheck J m width 5 (planeFullMask width) &&
    rs.all (planeVertexValid width) &&
    planeFusedZeroCheck p S q (planeRange16 m width) C width rs := by
  simp only [compactStrictCheck,strictNat_eq]

/-- One closed check certifies every lane against its linked real
claims. All intermediate expressions are mathematical definitions. -/
theorem compactStrictCheck_sound {T:CompactClaimTable}
    {PC QC D U S C R J width l pid qid:ℕ} {rs:Route}
    (hl:l<width)
    (hp:planeWord PC width l 256=T.record pid)
    (hq:planeWord QC width l 256=T.record qid)
    (hpid:pid<2^32) (hqid:qid<2^32)
    (h:compactStrictCheck PC QC D U S C R J width rs=true):
    qid<pid ∧ ((T.claim qid).Sound→∀ i j:Fin (T.claim pid).n,i≠j→
      (planeWord C width l 256).testBit (16*i.val+j.val)=true→
      ∀ a t:Tree (T.claim pid).n,¬selectsWithin (.cmp i j a t)
        (rel (wordMatrix (T.claim pid).n (T.claim pid).word))
        (T.claim pid).k (T.claim pid).b) := by
  rw [compactStrictCheck_unfold] at h
  dsimp only at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨hR,hn,hm,hEarlier,hRankAdd,hRankNext,hRankRev,hRankFwd,
    hBudgetNext,hBudgetLess,hCut,hAsc,hDiag,hDU,hSize,hRank,hLess,hRoute,hFuse⟩:=h
  have hpn:=compactSizeBound hl hp hn
  have hqn:=compactSizeBound hl hq hm
  exact planeCompactLinkedGroup_sound hl hR hp hq hpid hqid hpn hqn
    rfl rfl rfl rfl rfl rfl rfl rfl hEarlier hRankAdd hRankNext hRankRev hRankFwd
    hBudgetNext hBudgetLess hDU hSize hRank hLess hCut hAsc hDiag hRoute hFuse

#print axioms compactStrictCheck_sound
#print axioms compactStrictCheck_unfold
end SelectionProjection.Certificate.WideGeneral
