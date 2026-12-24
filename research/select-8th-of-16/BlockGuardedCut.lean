import GuardedWideLedger
import WordClaimGroupBlocks
namespace SelectionProjection.Certificate.WideGeneral
open Finset
def blockGuardedCutCheck (n P k b : ℕ) (G : GuardedCut) : Bool :=
  if hn:0<n then
    let C:=G.base.cut.unpack hn
    blockProjectionCheck (wordRows n P) C k b G.base.charge &&
    decide (G.base.kept=retainedWord n C.d C.u) &&
    allFin n (fun i=>
      (G.X.testBit i.val == C.xB (wordMatrix n P) i) &&
      (G.Y.testBit i.val == C.yB (wordMatrix n P) i)) &&
    allFin n (fun i=>allFin n (fun j=>
      !G.base.extra.testBit (16*i.val+j.val) || cachedExtraGuard C G.X G.Y i j))
  else false

theorem blockGuardedCutCheck_sound {n P k b : ℕ} {G : GuardedCut}
    (hn:0<n) (h16:n≤16) (h:blockGuardedCutCheck n P k b G=true) :
    BlockProjectionValid (wordMatrix n P) (G.base.cut.unpack hn) k b G.base.charge ∧
    (∀ i:Fin n,G.base.kept.testBit i.val=true  →  ∃ j,(G.base.cut.unpack hn).keep i=some j) ∧
    (∀ j:Fin G.base.cut.m,G.base.kept.testBit ((G.base.cut.unpack hn).embed j).val=true) ∧
    ∀ i j:Fin n,G.base.extra.testBit (16*i.val+j.val)=true  → 
      (G.base.cut.unpack hn).extraGuardB (wordMatrix n P) i j=true := by
  simp only [blockGuardedCutCheck,dif_pos hn,Bool.and_eq_true,allFin_iff,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hcut,hs⟩,hxy⟩,he⟩:=h
  have hc:=blockProjectionCheck_valid hcut
  rw [wordRows_eq h16] at hc
  have hv:=hc.1
  let K:=G.base.cut.unpack hn
  let C:=K.toCut hv
  refine ⟨hc,?_,?_,?_⟩
  · intro i hi
    rw [hs,retainedWord_correct] at hi
    have ⟨hd,hu⟩ : K.d.testBit i.val=false ∧ K.u.testBit i.val=false := by
      simpa [K] using hi
    have hD:i∉C.D := by simp [C,K,CutData.toCut,maskSet,hd]
    have hU:i∉C.U := by simp [C,K,CutData.toCut,maskSet,hu]
    have hh:=C.retained i |>.mpr ⟨hD,hU⟩
    cases hj:K.keep i
    · exact False.elim (hh hj)
    · exact ⟨_,rfl⟩
  · intro j
    have ⟨hD,hU⟩:=C.some_outside (C.ret j)
    have hd : K.d.testBit (K.embed j).val=false := by
      cases h:K.d.testBit (K.embed j).val
      · rfl
      · exact False.elim (hD (by simpa [C,K,CutData.toCut,maskSet] using h))
    have hu : K.u.testBit (K.embed j).val=false := by
      cases h:K.u.testBit (K.embed j).val
      · rfl
      · exact False.elim (hU (by simpa [C,K,CutData.toCut,maskSet] using h))
    rw [hs,retainedWord_correct]
    change (!(K.d.testBit (K.embed j).val || K.u.testBit (K.embed j).val))=true
    simp [hd,hu]
  · intro i j hi
    have hh:=he i j
    simp [hi] at hh
    rwa [←cachedExtraGuard_eq (hX:=fun i=>(hxy i).1) (hY:=fun i=>(hxy i).2)]

theorem wideBatchGroup_sound_blocks {B : WideBatch} {q : WordClaim}
    {n P k b l : ℕ} {G : WordCut} {rev : Bool}
    (hB:B.check=true)
    (hn:0<n) (h16:n≤16) (hC : BlockProjectionValid (wordMatrix n P) (G.cut.unpack hn) k b G.charge ∧ (∀ i:Fin n,G.kept.testBit i.val=true → ∃ j,(G.cut.unpack hn).keep i=some j) ∧ (∀ j:Fin G.cut.m,G.kept.testBit ((G.cut.unpack hn).embed j).val=true) ∧ ∀ i j:Fin n,G.extra.testBit (16*i.val+j.val)=true → (G.cut.unpack hn).extraGuardB (wordMatrix n P) i j=true) (hm:0<G.cut.m) (hm16:G.cut.m≤16)
    (hl:l<2^B.logSize) (hqN:q.n=G.cut.m) (hq:q.Sound)
    (hj:k-(maskSet n G.cut.d).card<G.cut.m)
    (hk:q.k=(if rev then G.cut.m-1-(k-(maskSet n G.cut.d).card) else k-(maskSet n G.cut.d).card))
    (hb:b-G.charge-1≤q.b)
    (hp:laneSlice B.WP 256 l=P)
    (hqword:laneSlice B.WQ 256 l=q.oriented rev)
    (hs:laneSlice B.WS 256 l=G.kept)
    (ht:laneSlice B.WT 256 l=2^G.cut.m-1)
    (he:laneSlice B.WE 256 l=G.extra)
    {i j : Fin n} (hne:i≠j)
    (hc:(laneSlice B.coverage 256 l).testBit (16*i.val+j.val)=true):
    ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k b := by
  obtain ⟨hv,hr,hi,hcover⟩:=WideBatch.check_sound hB
  obtain ⟨hcut,hkeep,hE,hx⟩:=hC
  have hmap:allNat G.cut.m (fun i=>(laneSlice B.WS 256 l).testBit (G.cut.embed[i]!%n))=true := by
    rw [hs]
    apply allNat_iff.mpr
    exact hE
  have href:=wideSetRefCheck (n:=n) (m:=G.cut.m) (embed:=G.cut.embed)
    hl h16 hv hr ht hi hmap hn
  rw [hp,hqword,hs] at href
  have hword:=wideGroupCover_lane (WQ:=B.WQ) (WS:=B.WS) (WE:=B.WE) (xs:=B.routes) hl hv
  have hpos:16*i.val+j.val<256:=by have:=i.isLt;have:=j.isLt;omega
  have hh:=hword _ hpos
  rw [hqword,hs,he] at hh
  rw [laneSlice_bit,hcover] at hc
  simp only [hpos,decide_true,Bool.and_true] at hc
  rw [hh] at hc
  exact wordClaim_groupMask_sound_blocks hn h16 hm hqN hm16 hq hcut hj hk hb href hkeep hx hne hc

#print axioms blockGuardedCutCheck_sound
#print axioms wideBatchGroup_sound_blocks
end SelectionProjection.Certificate.WideGeneral
