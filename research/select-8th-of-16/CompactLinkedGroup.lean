import CompactRecordFields
namespace SelectionProjection.Certificate.WideGeneral
open Finset MaskGeneral
theorem planeCompactLinkedGroup_sound {T:CompactClaimTable}
    {PC QC PP QQ NN MM KK RK BB QB JJ DD UU SS CC R Sum Next BudgetNext width l pid qid:ℕ}
    {rs:Route}
    (hl:l<width) (hR:R<2^width)
    (hp:planeWord PC width l 256=T.record pid)
    (hq:planeWord QC width l 256=T.record qid)
    (hpid:pid<2^32) (hqid:qid<2^32)
    (hpn:(T.claim pid).n≤16) (hqn:(T.claim qid).n≤16)
    (hPP:PP=planeUpperDecode PC width)
    (hQQ:QQ=planeOrient (planeUpperDecode QC width) R width)
    (hNN:NN=planeField PC width 120 5)
    (hMM:MM=planeField QC width 120 5)
    (hKK:KK=planeField PC width 125 5)
    (hRK:RK=planeField QC width 125 5)
    (hBB:BB=planeField PC width 130 5)
    (hQB:QB=planeField QC width 130 5)
    (hEarlier:planeLessAllCheck (QC>>>(width*144)) (PC>>>(width*144)) width 32
      (planeFullMask width)=true)
    (hRankAdd:planeAddCheck JJ RK Sum width 5=true)
    (hRankNext:planeAddCheck Sum (planeConst width 5 1) Next width 5=true)
    (hRankRev:planeEqMasked MM Next R width 3=true)
    (hRankFwd:planeEqMasked JJ RK (planeFullMask width^^^R) width 3=true)
    (hBudgetNext:planeAddCheck QB (planeConst width 5 2) BudgetNext width 5=true)
    (hBudgetLess:planeLessAllCheck BB BudgetNext width 5 (planeFullMask width)=true)
    (hSize:planeAddCheck (planePop DD width 16) (planePop UU width 16)
      (planeAddAux (planePop DD width 16) (planePop UU width 16) width 0 5).1 width 5=true)
    (hN:planeAddCheck (planeAddAux (planePop DD width 16) (planePop UU width 16) width 0 5).1 MM NN width 5=true)
    (hK:planeAddCheck (planePop DD width 16) JJ KK width 5=true)
    (hLess:planeLessAllCheck JJ MM width 5 (planeFullMask width)=true)
    (hCut:planeCutMasksCheck PP (planeRange16 NN width) DD UU SS width=true)
    (hAsc:PP&&&planeAscendingMask width=PP)
    (hDiag:QQ&&&planeDiagMask width=0)
    (hv:rs.all (planeVertexValid width)=true)
    (hFused:planeFusedZeroCheck PP SS QQ (planeRange16 MM width) CC width rs=true):
    qid<pid ∧ ((T.claim qid).Sound→∀ i j:Fin (T.claim pid).n,i≠j→
      (planeWord CC width l 256).testBit (16*i.val+j.val)=true→
      ∀ a t:Tree (T.claim pid).n,¬selectsWithin (.cmp i j a t)
        (rel (wordMatrix (T.claim pid).n (T.claim pid).word))
        (T.claim pid).k (T.claim pid).b) := by
  refine ⟨compactEarlier_record hl hp hq hpid hqid hEarlier,?_⟩
  intro hqs
  have hPN:planeWord NN width l 5=(T.claim pid).n:=hNN ▸ compactField_n hl hp
  have hQN:planeWord MM width l 5=(T.claim qid).n:=hMM ▸ compactField_n hl hq
  have hPK:planeWord KK width l 5=(T.claim pid).k:=hKK ▸ compactField_k hl hp
  have hQK:planeWord RK width l 5=(T.claim qid).k:=hRK ▸ compactField_k hl hq
  have hPB:planeWord BB width l 5=(T.claim pid).b:=hBB ▸ compactField_b hl hp
  have hQb:planeWord QB width l 5=(T.claim qid).b:=hQB ▸ compactField_b hl hq
  have hPW:planeWord PP width l 256=(T.claim pid).word:=hPP ▸ compactField_word hl hp
  have hQW:planeWord QQ width l 256=(T.claim qid).oriented (R.testBit l):=by
    rw [hQQ,planeOrient_extract hl hR,compactField_word hl hq]
    rfl
  have hRank:=planeRankCheck_sound hl hR hRankAdd hRankNext hRankRev hRankFwd
  rw [hQK,hQN] at hRank
  have hBudget:=planeBudgetCheck_sound hl hBudgetNext hBudgetLess
  rw [hQb] at hBudget
  have hpn':planeWord NN width l 5≤16:=hPN ▸ hpn
  have hproof:∀ i j:Fin (planeWord NN width l 5),i≠j→
      (planeWord CC width l 256).testBit (16*i.val+j.val)=true→
      ∀ a t:Tree (planeWord NN width l 5),¬selectsWithin (.cmp i j a t)
        (rel (wordMatrix (planeWord NN width l 5) (planeWord PP width l 256)))
        (planeWord KK width l 5) (planeWord BB width l 5):=by
    intro i j hne hc
    exact planeFusedZeroGroup_sound hl hpn' hqn hqs hQN hQW hRank hBudget hSize hN hK
      hLess hCut hAsc hDiag hv hFused hne hc
  rw [hPK,hPB,hPW] at hproof
  generalize hsize : planeWord NN width l 5=n at hproof hPN
  rw [hPN] at hproof
  exact hproof


#print axioms planeCompactLinkedGroup_sound
end SelectionProjection.Certificate.WideGeneral
