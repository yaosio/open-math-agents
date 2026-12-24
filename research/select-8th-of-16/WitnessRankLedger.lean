import WitnessRankCut
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset
def witnessRankBranchCheck {n : ℕ} (hn:0<n) (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (Z : PackedTopo) (pivot : ℕ) (cuts : Array RankedGeoCut)
    (wits : Array (Array ℕ × Array ℕ)) (groups : List GroupLink) (cls : Fin n→Fin n) (mode : CoverageMode) : Bool :=
  decide (0<b) &&
  allFin cuts.size (fun i=>witnessRankCutCheck n P k b Z cuts[i.val] wits[i.val]!.1 wits[i.val]!.2) &&
  groups.all (rankedGeoLinkCheck L BL n P k b cuts) &&
  modeCheck hn P k Z pivot (groups.map (cachedLinkMask BL)) cls mode

theorem witnessRankBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {Z : PackedTopo} {pivot : ℕ} {cuts : Array RankedGeoCut}
    {wits : Array (Array ℕ × Array ℕ)} {groups : List GroupLink} {cls : Fin n→Fin n} {mode : CoverageMode}
    (hn:0<n) (h16:n≤16) (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL)
    (h:witnessRankBranchCheck hn L BL P k b Z pivot cuts wits groups cls mode=true) :
    Hard (wordMatrix n P) k b := by
  apply rankedDirectGeoBranchCheck_sound (mode:=mode) hn h16 hp hb
  simp only [witnessRankBranchCheck,rankedDirectGeoBranchCheck,Bool.and_eq_true,List.all_eq_true,allFin_iff] at *
  obtain ⟨⟨⟨hpos,hcuts⟩,hg⟩,hu⟩:=h
  refine ⟨⟨⟨hpos,?_⟩,hg⟩,hu⟩
  intro G hG
  have hm : G∈cuts := by simpa using hG
  obtain ⟨i,hi⟩:=Array.mem_iff_getElem?.mp hm
  obtain ⟨hb,hg⟩:=Array.getElem?_eq_some_iff.mp hi
  have h0:=hcuts ⟨i,hb⟩
  change witnessRankCutCheck n P k b Z cuts[i] wits[i]!.1 wits[i]!.2=true at h0
  rw [hg] at h0
  exact witnessRankCut_toOld h16 h0

inductive WitnessRankRule where
  | other (r : Rule)
  | grouped (Z : PackedTopo) (pivot : ℕ) (cuts : Array RankedGeoCut)
      (wits : Array (Array ℕ × Array ℕ)) (groups : List GroupLink) (classes : Array ℕ) (mode : CoverageMode)

def witnessRankLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : WitnessRankRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped Z pivot cuts wits groups cls mode=>
      witnessRankBranchCheck hn L BL c.word c.k c.b Z pivot cuts wits groups
        (fun i=>pickFin hn cls[i.val]!) mode
  else false

theorem witnessRankLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : WitnessRankRule)
    (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL) (h:witnessRankLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [witnessRankLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r=>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped Z pivot cuts wits groups cls mode=>
      exact witnessRankBranchCheck_sound hn h16 hp hb h
  · simp [witnessRankLookupStep,hn] at h

def checkedWitnessRankStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedDiagonalBatch) (c : WordClaim) (r : WitnessRankRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : witnessRankLookupStep (dataLookup data) (localDiagonalLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,witnessRankLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localDiagonalLookup_sound batches) h⟩

#print axioms checkedWitnessRankStepPure
end SelectionProjection.Certificate.WideGeneral
