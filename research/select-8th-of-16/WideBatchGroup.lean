import WideGroupCover
import WordClaimGroup
namespace SelectionProjection.Certificate
open Finset

structure WordCut where
  cut : PackedCut
  charge : ℕ
  kept : ℕ
  extra : ℕ

def retainedWord (n D U : ℕ) : ℕ :=
  (2^n-1)&&&((2^n-1)^^^(D|||U))

theorem retainedWord_correct (n D U : ℕ) (i : Fin n) :
    (retainedWord n D U).testBit i.val=(!(D.testBit i.val || U.testBit i.val)) := by
  simp only [retainedWord,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_two_pow_sub_one,show i.val<n from i.isLt,decide_true,Bool.true_and]
  cases D.testBit i.val <;> cases U.testBit i.val <;> rfl

def wordCutCheck (n P k b : ℕ) (G : WordCut) : Bool :=
  if hn:0<n then
    let C:=G.cut.unpack hn
    linearProjectionCheck (wordMatrix n P) C k b G.charge &&
    decide (G.kept=retainedWord n C.d C.u) &&
    allFin n (fun i=>allFin n (fun j=>
      !G.extra.testBit (16*i.val+j.val) || C.extraGuardB (wordMatrix n P) i j))
  else false

theorem wordCutCheck_sound {n P k b : ℕ} {G : WordCut}
    (hn:0<n) (h:wordCutCheck n P k b G=true) :
    projectionCheck (wordMatrix n P) (G.cut.unpack hn) k b G.charge=true ∧
    (∀ i:Fin n,G.kept.testBit i.val=true  →  ∃ j,(G.cut.unpack hn).keep i=some j) ∧
    (∀ j:Fin G.cut.m,G.kept.testBit ((G.cut.unpack hn).embed j).val=true) ∧
    ∀ i j:Fin n,G.extra.testBit (16*i.val+j.val)=true  → 
      (G.cut.unpack hn).extraGuardB (wordMatrix n P) i j=true := by
  simp only [wordCutCheck,dif_pos hn,Bool.and_eq_true,allFin_iff,decide_eq_true_eq] at h
  obtain ⟨⟨hcut,hs⟩,he⟩:=h
  have hc:=linearProjectionCheck_valid hcut
  obtain ⟨hv,_,_,_,_,_,_,_,_⟩:=of_decide_eq_true hc
  let K:=G.cut.unpack hn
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
    exact hh

structure WideBatch where
  logSize : ℕ
  WP : ℕ
  WQ : ℕ
  WS : ℕ
  WT : ℕ
  WE : ℕ
  routes : DirectRoute
  renamed : ℕ
  coverage : ℕ

def WideBatch.check (B : WideBatch) : Bool :=
  B.routes.all (wideStageValid B.logSize) &&
  wideSetRangeCheck B.WS B.WT B.logSize B.routes &&
  decide (B.renamed=wideRouteDirect B.WQ B.logSize B.routes) &&
  (let A:=B.WP&&&wideRect B.WS B.WS B.logSize
   decide (A&&&B.renamed=A)) &&
  decide (B.coverage=((B.renamed|||wideTranspose B.renamed B.logSize)&&&
    wideRect B.WS B.WS B.logSize)|||B.WE)

theorem WideBatch.check_sound {B : WideBatch} (h:B.check=true) :
    B.routes.all (wideStageValid B.logSize)=true ∧
    wideSetRangeCheck B.WS B.WT B.logSize B.routes=true ∧
    wideDirectInclusionCheck B.WP B.WQ B.WS B.logSize B.routes=true ∧
    B.coverage=wideGroupCover B.WQ B.WS B.WE B.logSize B.routes := by
  simp only [WideBatch.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hv,hr⟩,hq⟩,hi⟩,hc⟩:=h
  rw [hq] at hi hc
  exact ⟨hv,hr,by simpa [wideDirectInclusionCheck] using hi,hc⟩

theorem wideBatchGroup_sound {B : WideBatch} {q : WordClaim}
    {n P k b l : ℕ} {G : WordCut} {rev : Bool}
    (hB:B.check=true) (hC:wordCutCheck n P k b G=true)
    (hn:0<n) (h16:n≤16) (hm:0<G.cut.m) (hm16:G.cut.m≤16)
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
  obtain ⟨hcut,hkeep,hE,hx⟩:=wordCutCheck_sound hn hC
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
  exact wordClaim_groupMask_sound hn h16 hm hqN hm16 hq hcut hj hk hb href hkeep hx hne hc

#print axioms WideBatch.check_sound
#print axioms wideBatchGroup_sound
end SelectionProjection.Certificate
