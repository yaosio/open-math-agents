import RankedGeoLedger
import AscendingCoverage
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset
def ascendingModeCheck {n : ℕ} (hn:0<n) (P k pivot : ℕ)
    (words : List ℕ) (cls : Fin n→Fin n) (mode : CoverageMode) : Bool :=
  match mode with
  | .direct second=>ascendingDirectCoverageCheck P k pivot words cls (fun i=>pickFin hn second[i.val]!)
  | .legacy reps cover=>modeCheck hn P k (ascendingTopo n) pivot words cls (.legacy reps cover)

theorem ascendingModeCheck_sound {n P k pivot : ℕ}
    {words : List ℕ} {cls : Fin n→Fin n} {mode : CoverageMode}
    (hn:0<n) (h:ascendingModeCheck hn P k pivot words cls mode=true) :
    modeCheck hn P k (ascendingTopo n) pivot words cls mode=true := by
  cases mode with
  | direct second=>
    simp only [ascendingModeCheck] at h
    exact ascendingDirectCoverageCheck_toOld h
  | legacy reps cover=>exact h

def ascendingBranchCheck {n : ℕ} (hn:0<n) (L : WordLookup) (BL : CacheLookup)
    (P k b pivot : ℕ) (cuts : Array RankedGeoCut)
    (groups : List GroupLink) (cls : Fin n→Fin n) (mode : CoverageMode) : Bool :=
  decide (0<b) &&
  cuts.toList.all (rankedGeoCutCheck n P k b (ascendingTopo n)) &&
  groups.all (rankedGeoLinkCheck L BL n P k b cuts) &&
  ascendingModeCheck hn P k pivot (groups.map (cachedLinkMask BL)) cls mode

theorem ascendingBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b pivot : ℕ} {cuts : Array RankedGeoCut}
    {groups : List GroupLink} {cls : Fin n→Fin n} {mode : CoverageMode}
    (hn:0<n) (h16:n≤16) (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL)
    (h:ascendingBranchCheck hn L BL P k b pivot cuts groups cls mode=true) :
    Hard (wordMatrix n P) k b := by
  apply rankedDirectGeoBranchCheck_sound (mode:=mode) (Z:=ascendingTopo n) hn h16 hp hb
  simp only [ascendingBranchCheck,rankedDirectGeoBranchCheck,Bool.and_eq_true] at *
  exact ⟨h.1,ascendingModeCheck_sound hn h.2⟩

inductive AscendingRule where
  | other (r : Rule)
  | grouped (pivot : ℕ) (cuts : Array RankedGeoCut)
      (groups : List GroupLink) (classes : Array ℕ) (mode : CoverageMode)

def ascendingLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : AscendingRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped pivot cuts groups cls mode=>
      ascendingBranchCheck hn L BL c.word c.k c.b pivot cuts groups
        (fun i=>pickFin hn cls[i.val]!) mode
  else false

theorem ascendingLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : AscendingRule)
    (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL) (h:ascendingLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [ascendingLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r=>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped pivot cuts groups cls mode=>
      exact ascendingBranchCheck_sound hn h16 hp hb h
  · simp [ascendingLookupStep,hn] at h

def checkedAscendingStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedDiagonalBatch) (c : WordClaim) (r : AscendingRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : ascendingLookupStep (dataLookup data) (localDiagonalLookup batches) c r=true) : CheckedWordClaim :=
  ⟨c,ascendingLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localDiagonalLookup_sound batches) h⟩

#print axioms checkedAscendingStepPure
end SelectionProjection.Certificate.WideGeneral
