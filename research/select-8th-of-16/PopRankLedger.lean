import PopRankCut
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset
def popRankBranchCheck {n : ℕ} (hn:0<n) (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (Z : PackedTopo) (pivot : ℕ) (cuts : Array RankedGeoCut)
    (groups : List GroupLink) (cls : Fin n→Fin n) (mode : CoverageMode) : Bool :=
  decide (0<b) &&
  cuts.toList.all (popRankCutCheck n P k b Z) &&
  groups.all (rankedGeoLinkCheck L BL n P k b cuts) &&
  modeCheck hn P k Z pivot (groups.map (cachedLinkMask BL)) cls mode

theorem popRankBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {Z : PackedTopo} {pivot : ℕ} {cuts : Array RankedGeoCut}
    {groups : List GroupLink} {cls : Fin n→Fin n} {mode : CoverageMode}
    (hn:0<n) (h16:n≤16) (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL)
    (h:popRankBranchCheck hn L BL P k b Z pivot cuts groups cls mode=true) :
    Hard (wordMatrix n P) k b := by
  apply rankedDirectGeoBranchCheck_sound (mode:=mode) hn h16 hp hb
  simp only [popRankBranchCheck,rankedDirectGeoBranchCheck,Bool.and_eq_true,List.all_eq_true] at *
  obtain ⟨⟨⟨hpos,hcuts⟩,hg⟩,hu⟩:=h
  refine ⟨⟨⟨hpos,?_⟩,hg⟩,hu⟩
  intro G hG
  rw [←popRankCut_eq _ _ h16]
  exact hcuts G hG

inductive PopRankRule where
  | other (r : Rule)
  | grouped (Z : PackedTopo) (pivot : ℕ) (cuts : Array RankedGeoCut)
      (groups : List GroupLink) (classes : Array ℕ) (mode : CoverageMode)

def popRankLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : PopRankRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped Z pivot cuts groups cls mode=>
      popRankBranchCheck hn L BL c.word c.k c.b Z pivot cuts groups
        (fun i=>pickFin hn cls[i.val]!) mode
  else false

theorem popRankLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : PopRankRule)
    (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL) (h:popRankLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [popRankLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r=>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped Z pivot cuts groups cls mode=>
      exact popRankBranchCheck_sound hn h16 hp hb h
  · simp [popRankLookupStep,hn] at h

def checkedPopRankStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedDiagonalBatch) (c : WordClaim) (r : PopRankRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : popRankLookupStep (dataLookup data) (localDiagonalLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,popRankLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localDiagonalLookup_sound batches) h⟩

#print axioms checkedPopRankStepPure
end SelectionProjection.Certificate.WideGeneral
