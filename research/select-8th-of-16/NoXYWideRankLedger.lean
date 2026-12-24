import NoXYWideRankCut
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset
def noXYWideBranchCheck {n : ℕ} (hn:0<n) (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (Z : PackedTopo) (pivot : ℕ) (cuts : Array RankedGeoCut)
    (groups : List GroupLink) (cls : Fin n→Fin n) (mode : CoverageMode) : Bool :=
  decide (0<b) &&
  cuts.toList.all (noXYWideRankCutCheck n P k b Z) &&
  groups.all (rankedGeoLinkCheck L BL n P k b cuts) &&
  modeCheck hn P k Z pivot (groups.map (cachedLinkMask BL)) cls mode

theorem noXYWideBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {Z : PackedTopo} {pivot : ℕ} {cuts : Array RankedGeoCut}
    {groups : List GroupLink} {cls : Fin n→Fin n} {mode : CoverageMode}
    (hn:0<n) (h16:n≤16) (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL)
    (h:noXYWideBranchCheck hn L BL P k b Z pivot cuts groups cls mode=true) :
    Hard (wordMatrix n P) k b := by
  apply rankedDirectGeoBranchCheck_sound (mode:=mode) hn h16 hp hb
  simp only [noXYWideBranchCheck,rankedDirectGeoBranchCheck,Bool.and_eq_true,List.all_eq_true] at *
  obtain ⟨⟨⟨hpos,hcuts⟩,hg⟩,hu⟩:=h
  refine ⟨⟨⟨hpos,?_⟩,hg⟩,hu⟩
  intro G hG
  exact noXYWideRankCut_toOld h16 (hcuts G hG)

inductive NoXYWideRule where
  | other (r : Rule)
  | grouped (Z : PackedTopo) (pivot : ℕ) (cuts : Array RankedGeoCut)
      (groups : List GroupLink) (classes : Array ℕ) (mode : CoverageMode)

def noXYWideLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : NoXYWideRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped Z pivot cuts groups cls mode=>
      noXYWideBranchCheck hn L BL c.word c.k c.b Z pivot cuts groups
        (fun i=>pickFin hn cls[i.val]!) mode
  else false

theorem noXYWideLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : NoXYWideRule)
    (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL) (h:noXYWideLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [noXYWideLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r=>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped Z pivot cuts groups cls mode=>
      exact noXYWideBranchCheck_sound hn h16 hp hb h
  · simp [noXYWideLookupStep,hn] at h

def checkedNoXYWideStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedDiagonalBatch) (c : WordClaim) (r : NoXYWideRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : noXYWideLookupStep (dataLookup data) (localDiagonalLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,noXYWideLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localDiagonalLookup_sound batches) h⟩

#print axioms checkedNoXYWideStepPure
end SelectionProjection.Certificate.WideGeneral
