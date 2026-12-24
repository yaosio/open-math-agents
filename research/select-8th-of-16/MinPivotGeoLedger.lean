import GeoSharedCut
import MinPivotSharedLedger
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def minPivotGeoBranchCheck {n : ℕ} (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (Z : PackedTopo) (pivot : ℕ) (cuts : Array GeoWordCut) (groups : List GroupLink)
    (reps : List (Fin n×Fin n)) (cls : Fin n→Fin n) (cover : ℕ) : Bool :=
  decide (0<b) &&
  cuts.toList.all (geoSharedWordCutCheck n P k b Z) &&
  groups.all (minPivotSharedLinkCheck L BL n P k b ((cuts.map GeoWordCut.toWordCut).map (sharedCut Z))) &&
  minPivotUnionCoverageCheck (n:=n) P k Z pivot (groups.map (cachedLinkMask BL)) reps cls cover

theorem minPivotGeoBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {Z : PackedTopo} {pivot : ℕ} {cuts : Array GeoWordCut} {groups : List GroupLink}
    {reps : List (Fin n×Fin n)} {cls : Fin n→Fin n} {cover : ℕ}
    (hn:0<n) (h16:n≤16) (hp:WordLookupSound L) (hb:CacheLookupSound BL)
    (h:minPivotGeoBranchCheck L BL P k b Z pivot cuts groups reps cls cover=true) :
    Hard (wordMatrix n P) k b := by
  apply minPivotSharedBranchCheck_sound (cuts:=cuts.map GeoWordCut.toWordCut) hn h16 hp hb
  simp only [minPivotGeoBranchCheck,minPivotSharedBranchCheck,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at *
  obtain ⟨⟨⟨hpos,hc⟩,hg⟩,hu⟩:=h
  refine ⟨⟨⟨hpos,?_⟩,hg⟩,hu⟩
  intro G hG
  rw [Array.toList_map] at hG
  obtain ⟨C,hC,rfl⟩:=List.mem_map.mp hG
  exact geoSharedWordCutCheck_sound hn (hc C hC)

inductive MinPivotGeoRule where
  | other (r : Rule)
  | grouped (Z : PackedTopo) (pivot : ℕ) (cuts : Array GeoWordCut) (groups : List GroupLink)
      (reps : List (ℕ×ℕ)) (classes : Array ℕ) (cover : ℕ)

def minPivotGeoLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : MinPivotGeoRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped Z pivot cuts groups reps cls cover =>
      minPivotGeoBranchCheck L BL c.word c.k c.b Z pivot cuts groups
        (reps.map (fun (i,j)=>(pickFin hn i,pickFin hn j)))
        (fun i=>pickFin hn cls[i.val]!) cover
  else false

theorem minPivotGeoLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : MinPivotGeoRule)
    (hp:WordLookupSound L) (hb:CacheLookupSound BL) (h:minPivotGeoLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [minPivotGeoLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r =>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped Z pivot cuts groups reps cls cover =>
      exact minPivotGeoBranchCheck_sound hn h16 hp hb h
  · simp [minPivotGeoLookupStep,hn] at h

def checkedMinPivotGeoStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedCacheBatch) (c : WordClaim) (r : MinPivotGeoRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : minPivotGeoLookupStep (dataLookup data) (localCacheLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,minPivotGeoLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localCacheLookup_sound batches) h⟩

#print axioms checkedMinPivotGeoStepPure
end SelectionProjection.Certificate.WideGeneral
