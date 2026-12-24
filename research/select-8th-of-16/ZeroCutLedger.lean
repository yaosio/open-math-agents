import ZeroCut
import PureChunkLedger
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def fastWordCutCheck (n P k b : ℕ) (G : WordCut) : Bool :=
  if G.extra=0 then
    if hn:0<n then
      let C:=G.cut.unpack hn
      linearProjectionCheck (wordMatrix n P) C k b G.charge &&
      decide (G.kept=retainedWord n C.d C.u)
    else false
  else if G.charge=0 then zeroWordCutCheck n P k b G
  else wordCutCheck n P k b G

theorem fastWordCutCheck_sound {n P k b : ℕ} {G : WordCut}
    (h16:n≤16) (h:fastWordCutCheck n P k b G=true) : wordCutCheck n P k b G=true := by
  by_cases he:G.extra=0
  · by_cases hn:0<n
    · simp only [fastWordCutCheck,if_pos he,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
      simp only [wordCutCheck,dif_pos hn,he,Nat.zero_testBit,Bool.not_false,Bool.true_or,allFin_iff,
        Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨h,fun _ _=>True.intro⟩
    · simp [fastWordCutCheck,he,hn] at h
  · by_cases hc:G.charge=0
    · exact zeroWordCutCheck_sound h16 (by simpa [fastWordCutCheck,he,hc] using h)
    · simpa [fastWordCutCheck,he,hc] using h

def fastCutBranchCheck {n : ℕ} (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (cuts : Array WordCut) (groups : List GroupLink)
    (reps : List (Fin n×Fin n)) (cls : Fin n→Fin n) (cover : ℕ) : Bool :=
  decide (0<b) &&
  cuts.toList.all (fastWordCutCheck n P k b) &&
  groups.all (cachedLinkCheck L BL n P k b cuts) &&
  wordUnionCoverageCheck (wordMatrix n P) k (groups.map (cachedLinkMask BL)) reps cls cover

theorem fastCutBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {cuts : Array WordCut} {groups : List GroupLink}
    {reps : List (Fin n×Fin n)} {cls : Fin n→Fin n} {cover : ℕ}
    (h16:n≤16) (hp:WordLookupSound L) (hb:CacheLookupSound BL)
    (h:fastCutBranchCheck L BL P k b cuts groups reps cls cover=true) :
    Hard (wordMatrix n P) k b := by
  apply cachedBatchBranchCheck_sound hp hb
  simp only [fastCutBranchCheck,cachedBatchBranchCheck,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq] at *
  obtain ⟨⟨⟨hp',hc⟩,hg⟩,hu⟩:=h
  exact ⟨⟨⟨hp',fun G hG=>fastWordCutCheck_sound h16 (hc G hG)⟩,hg⟩,hu⟩

def fastCutLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : WordRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped cuts groups reps cls cover=>
      fastCutBranchCheck L BL c.word c.k c.b cuts groups
        (reps.map fun (i,j)=>(pickFin hn i,pickFin hn j))
        (fun i=>pickFin hn cls[i.val]!) cover
  else false

theorem fastCutLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : WordRule)
    (hp:WordLookupSound L) (hb:CacheLookupSound BL) (h:fastCutLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [fastCutLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r=>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped cuts groups reps cls cover=>exact fastCutBranchCheck_sound h16 hp hb h
  · simp [fastCutLookupStep,hn] at h

def checkedFastCutStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedCacheBatch) (c : WordClaim) (r : WordRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : fastCutLookupStep (dataLookup data) (localCacheLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,fastCutLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localCacheLookup_sound batches) h⟩

#print axioms checkedFastCutStepPure
end SelectionProjection.Certificate.WideGeneral
