import PlaneOrient
import PlaneRankBudget
import PlaneChronology
namespace SelectionProjection.Certificate.WideGeneral
open Finset MaskGeneral

/-- Crop a whole field from an ID-tagged table, avoiding a second copy of
its bitplanes in the certificate. -/
def planeField (W width off bits:ℕ):ℕ :=
  (W>>>(width*off))&&&planeFull width bits

theorem planeField_extract {W width off bits l:ℕ} (hl:l<width):
    planeWord (planeField W width off bits) width l bits=
    planeWord (W>>>(width*off)) width l bits := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp:p<bits
  · have hpos:width*p+l<width*bits:=by
      have hh:=Nat.mul_le_mul_left width (show p+1≤bits by omega)
      rw [Nat.mul_succ] at hh
      omega
    simp [planeField,planeWord_bit,Nat.testBit_and,planeFull,Nat.shiftLeft_eq,
      Nat.testBit_two_pow_sub_one,hp,hpos]
  · simp [planeWord_bit,hp]

theorem planeField_link_word {T:PackedClaimTable} {W width l id:ℕ}
    (hl:l<width) (h:planeWord W width l 512=T.record id):
    planeWord (planeField W width 0 256) width l 256=(T.claim id).word := by
  rw [planeField_extract hl]
  simpa using planeField_word h

theorem planeField_link_n {T:PackedClaimTable} {W width l id:ℕ}
    (hl:l<width) (h:planeWord W width l 512=T.record id) (hn:(T.claim id).n≤16):
    planeWord (planeField W width 256 5) width l 5=(T.claim id).n := by
  rw [planeField_extract hl]
  exact planeField_narrow (planeField_size h) (by omega) (by decide)

theorem planeField_link_k {T:PackedClaimTable} {W width l id:ℕ}
    (hl:l<width) (h:planeWord W width l 512=T.record id) (hk:(T.claim id).k<32):
    planeWord (planeField W width 264 5) width l 5=(T.claim id).k := by
  rw [planeField_extract hl]
  exact planeField_narrow (planeField_rank h) hk (by decide)

theorem planeField_link_b {T:PackedClaimTable} {W width l id:ℕ}
    (hl:l<width) (h:planeWord W width l 512=T.record id) (hb:(T.claim id).b<32):
    planeWord (planeField W width 272 5) width l 5=(T.claim id).b := by
  rw [planeField_extract hl]
  exact planeField_narrow (planeField_budget h) hb (by decide)

/-- The fused branch test uses the actual immutable parent and target
records. Only whole-table Boolean conditions are needed, not one new
Lean proof term for each group. -/
theorem planeLinkedGroup_sound {T:PackedClaimTable}
    {PC QC PP QQ NN MM KK RK BB QB JJ DD UU SS CC R Sum Next BudgetNext width l pid qid:ℕ}
    {rs:Route}
    (hl:l<width) (hR:R<2^width)
    (hp:planeWord PC width l 512=T.record pid)
    (hq:planeWord QC width l 512=T.record qid)
    (hpid:pid<2^32) (hqid:qid<2^32)
    (hpn:(T.claim pid).n≤16) (hqn:(T.claim qid).n≤16)
    (hpk:(T.claim pid).k<32) (hqk:(T.claim qid).k<32)
    (hpb:(T.claim pid).b<32) (hqb:(T.claim qid).b<32)
    (hPP:PP=planeField PC width 0 256)
    (hQQ:QQ=planeOrient (planeField QC width 0 256) R width)
    (hNN:NN=planeField PC width 256 5)
    (hMM:MM=planeField QC width 256 5)
    (hKK:KK=planeField PC width 264 5)
    (hRK:RK=planeField QC width 264 5)
    (hBB:BB=planeField PC width 272 5)
    (hQB:QB=planeField QC width 272 5)
    (hEarlier:planeLessAllCheck (QC>>>(width*288)) (PC>>>(width*288)) width 32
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
  refine ⟨planeEarlier_record hl hp hq hpid hqid hEarlier,?_⟩
  intro hqs
  have hPN:planeWord NN width l 5=(T.claim pid).n:=hNN ▸ planeField_link_n hl hp hpn
  have hQN:planeWord MM width l 5=(T.claim qid).n:=hMM ▸ planeField_link_n hl hq hqn
  have hPK:planeWord KK width l 5=(T.claim pid).k:=hKK ▸ planeField_link_k hl hp hpk
  have hQK:planeWord RK width l 5=(T.claim qid).k:=hRK ▸ planeField_link_k hl hq hqk
  have hPB:planeWord BB width l 5=(T.claim pid).b:=hBB ▸ planeField_link_b hl hp hpb
  have hQb:planeWord QB width l 5=(T.claim qid).b:=hQB ▸ planeField_link_b hl hq hqb
  have hPW:planeWord PP width l 256=(T.claim pid).word:=hPP ▸ planeField_link_word hl hp
  have hQW:planeWord QQ width l 256=(T.claim qid).oriented (R.testBit l):=by
    rw [hQQ,planeOrient_extract hl hR,planeField_link_word hl hq]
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

/-- Bounds on the full eight-bit fields are also checked across every
record at once, not by deciding over a huge Finset of table entries. -/
theorem planeRecord_bounds {T:PackedClaimTable} {W width l id:ℕ}
    (hl:l<width) (hr:planeWord W width l 512=T.record id)
    (hn:planeLessAllCheck (W>>>(width*256)) (planeConst width 8 17) width 8 (planeFullMask width)=true)
    (hk:planeLessAllCheck (W>>>(width*264)) (planeConst width 8 32) width 8 (planeFullMask width)=true)
    (hb:planeLessAllCheck (W>>>(width*272)) (planeConst width 8 32) width 8 (planeFullMask width)=true):
    (T.claim id).n≤16 ∧ (T.claim id).k<32 ∧ (T.claim id).b<32 := by
  have hm:(planeFullMask width).testBit l=true:=by simp [planeFullMask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hl]
  have hN:=planeLessAllCheck_sound hl hm hn
  rw [planeField_size hr,planeConst_extract hl (by decide : 17<2^8)] at hN
  have hK:=planeLessAllCheck_sound hl hm hk
  rw [planeField_rank hr,planeConst_extract hl (by decide : 32<2^8)] at hK
  have hB:=planeLessAllCheck_sound hl hm hb
  rw [planeField_budget hr,planeConst_extract hl (by decide : 32<2^8)] at hB
  exact ⟨by omega,hK,hB⟩

#print axioms planeRecord_bounds
#print axioms planeLinkedGroup_sound
#print axioms planeField_link_b
end SelectionProjection.Certificate.WideGeneral
