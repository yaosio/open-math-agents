import RankedGeoLedger
import PackedRepCoverage
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset
inductive PackedRepMode where
  | direct (second : Array ℕ) (R W : ℕ)
  | legacy (reps : List (ℕ×ℕ)) (cover : ℕ)
def PackedRepMode.toOld : PackedRepMode→CoverageMode
  | .direct s _ _=>.direct s
  | .legacy r c=>.legacy r c

def packedRepModeCheck {n : ℕ} (hn:0<n) (P k : ℕ) (Z : PackedTopo) (pivot : ℕ)
    (words : List ℕ) (cls : Fin n→Fin n) (mode : PackedRepMode) : Bool :=
  match mode with
  | .direct second R W=>packedRepCoverageCheck P k Z pivot words cls (fun i=>pickFin hn second[i.val]!) R W
  | .legacy reps cover=>modeCheck hn P k Z pivot words cls (.legacy reps cover)

theorem packedRepModeCheck_sound {n P k : ℕ} {Z : PackedTopo} {pivot : ℕ}
    {words : List ℕ} {cls : Fin n→Fin n} {mode : PackedRepMode}
    (hn:0<n) (h16:n≤16) (h:packedRepModeCheck hn P k Z pivot words cls mode=true) :
    modeCheck hn P k Z pivot words cls mode.toOld=true := by
  cases mode with
  | direct second R W=>
    simp only [packedRepModeCheck] at h
    simp only [PackedRepMode.toOld,modeCheck]
    exact packedRepCoverageCheck_toDirect h16 h
  | legacy reps cover=>exact h

def packedRepBranchCheck {n : ℕ} (hn:0<n) (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (Z : PackedTopo) (pivot : ℕ) (cuts : Array RankedGeoCut)
    (groups : List GroupLink) (cls : Fin n→Fin n) (mode : PackedRepMode) : Bool :=
  decide (0<b) &&
  cuts.toList.all (rankedGeoCutCheck n P k b Z) &&
  groups.all (rankedGeoLinkCheck L BL n P k b cuts) &&
  packedRepModeCheck hn P k Z pivot (groups.map (cachedLinkMask BL)) cls mode

theorem packedRepBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {Z : PackedTopo} {pivot : ℕ} {cuts : Array RankedGeoCut}
    {groups : List GroupLink} {cls : Fin n→Fin n} {mode : PackedRepMode}
    (hn:0<n) (h16:n≤16) (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL)
    (h:packedRepBranchCheck hn L BL P k b Z pivot cuts groups cls mode=true) :
    Hard (wordMatrix n P) k b := by
  apply rankedDirectGeoBranchCheck_sound (mode:=mode.toOld) hn h16 hp hb
  simp only [packedRepBranchCheck,rankedDirectGeoBranchCheck,Bool.and_eq_true] at *
  exact ⟨h.1,packedRepModeCheck_sound hn h16 h.2⟩

inductive PackedRepRule where
  | other (r : Rule)
  | grouped (Z : PackedTopo) (pivot : ℕ) (cuts : Array RankedGeoCut)
      (groups : List GroupLink) (classes : Array ℕ) (mode : PackedRepMode)

def packedRepLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : PackedRepRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped Z pivot cuts groups cls mode=>
      packedRepBranchCheck hn L BL c.word c.k c.b Z pivot cuts groups
        (fun i=>pickFin hn cls[i.val]!) mode
  else false

theorem packedRepLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : PackedRepRule)
    (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL) (h:packedRepLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [packedRepLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r=>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped Z pivot cuts groups cls mode=>
      exact packedRepBranchCheck_sound hn h16 hp hb h
  · simp [packedRepLookupStep,hn] at h

def checkedPackedRepStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedDiagonalBatch) (c : WordClaim) (r : PackedRepRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : packedRepLookupStep (dataLookup data) (localDiagonalLookup batches) c r=true) : CheckedWordClaim :=
  ⟨c,packedRepLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localDiagonalLookup_sound batches) h⟩

#print axioms checkedPackedRepStepPure
end SelectionProjection.Certificate.WideGeneral
