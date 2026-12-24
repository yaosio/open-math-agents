import RankedGeoLedger
import SlimRepCoverage
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset
inductive SlimRepMode where
  | direct (second : Array ℕ) (R W PT WT : ℕ)
  | legacy (reps : List (ℕ×ℕ)) (cover : ℕ)
def SlimRepMode.toOld : SlimRepMode→CoverageMode
  | .direct s _ _ _ _=>.direct s
  | .legacy r c=>.legacy r c

def slimRepModeCheck {n : ℕ} (hn:0<n) (P k : ℕ) (Z : PackedTopo) (pivot : ℕ)
    (words : List ℕ) (cls : Fin n→Fin n) (mode : SlimRepMode) : Bool :=
  match mode with
  |  .direct second R W PT WT=>slimRepCoverageCheck P k Z pivot words cls (fun i=>pickFin hn second[i.val]!) R W PT WT
  | .legacy reps cover=>modeCheck hn P k Z pivot words cls (.legacy reps cover)

theorem slimRepModeCheck_sound {n P k : ℕ} {Z : PackedTopo} {pivot : ℕ}
    {words : List ℕ} {cls : Fin n→Fin n} {mode : SlimRepMode}
    (hn:0<n) (h16:n≤16) (h:slimRepModeCheck hn P k Z pivot words cls mode=true) :
    modeCheck hn P k Z pivot words cls mode.toOld=true := by
  cases mode with
  | direct second R W PT WT=>
    simp only [slimRepModeCheck] at h
    simp only [SlimRepMode.toOld,modeCheck]
    exact packedRepCoverageCheck_toDirect h16 (slimRepCoverageCheck_toPacked h)
  | legacy reps cover=>exact h

def slimRepBranchCheck {n : ℕ} (hn:0<n) (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (Z : PackedTopo) (pivot : ℕ) (cuts : Array RankedGeoCut)
    (groups : List GroupLink) (cls : Fin n→Fin n) (mode : SlimRepMode) : Bool :=
  decide (0<b) &&
  cuts.toList.all (rankedGeoCutCheck n P k b Z) &&
  groups.all (rankedGeoLinkCheck L BL n P k b cuts) &&
  slimRepModeCheck hn P k Z pivot (groups.map (cachedLinkMask BL)) cls mode

theorem slimRepBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {Z : PackedTopo} {pivot : ℕ} {cuts : Array RankedGeoCut}
    {groups : List GroupLink} {cls : Fin n→Fin n} {mode : SlimRepMode}
    (hn:0<n) (h16:n≤16) (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL)
    (h:slimRepBranchCheck hn L BL P k b Z pivot cuts groups cls mode=true) :
    Hard (wordMatrix n P) k b := by
  apply rankedDirectGeoBranchCheck_sound (mode:=mode.toOld) hn h16 hp hb
  simp only [slimRepBranchCheck,rankedDirectGeoBranchCheck,Bool.and_eq_true] at *
  exact ⟨h.1,slimRepModeCheck_sound hn h16 h.2⟩

inductive SlimRepRule where
  | other (r : Rule)
  | grouped (Z : PackedTopo) (pivot : ℕ) (cuts : Array RankedGeoCut)
      (groups : List GroupLink) (classes : Array ℕ) (mode : SlimRepMode)

def slimRepLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : SlimRepRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped Z pivot cuts groups cls mode=>
      slimRepBranchCheck hn L BL c.word c.k c.b Z pivot cuts groups
        (fun i=>pickFin hn cls[i.val]!) mode
  else false

theorem slimRepLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : SlimRepRule)
    (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL) (h:slimRepLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [slimRepLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r=>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped Z pivot cuts groups cls mode=>
      exact slimRepBranchCheck_sound hn h16 hp hb h
  · simp [slimRepLookupStep,hn] at h

def checkedSlimRepStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedDiagonalBatch) (c : WordClaim) (r : SlimRepRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : slimRepLookupStep (dataLookup data) (localDiagonalLookup batches) c r=true) : CheckedWordClaim :=
  ⟨c,slimRepLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localDiagonalLookup_sound batches) h⟩

#print axioms checkedSlimRepStepPure
end SelectionProjection.Certificate.WideGeneral
