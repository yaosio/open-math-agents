import GeoSharedCut
import SharedTopoLedger
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def geoSharedBranchCheck {n : ℕ} (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (Z : PackedTopo) (cuts : Array GeoWordCut) (groups : List GroupLink)
    (reps : List (Fin n×Fin n)) (cls : Fin n→Fin n) (cover : ℕ) : Bool :=
  decide (0<b) &&
  packedTopoCheck n P Z &&
  cuts.toList.all (geoSharedWordCutCheck n P k b Z) &&
  groups.all (sharedBlockLinkCheck L BL n P k b ((cuts.map GeoWordCut.toWordCut).map (sharedCut Z))) &&
  wordUnionCoverageCheck (wordMatrix n P) k (groups.map (cachedLinkMask BL)) reps cls cover

theorem geoSharedBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {Z : PackedTopo} {cuts : Array GeoWordCut} {groups : List GroupLink}
    {reps : List (Fin n×Fin n)} {cls : Fin n→Fin n} {cover : ℕ}
    (hn:0<n) (h16:n≤16) (hp:WordLookupSound L) (hb:CacheLookupSound BL)
    (h:geoSharedBranchCheck L BL P k b Z cuts groups reps cls cover=true) :
    Hard (wordMatrix n P) k b := by
  apply sharedBlockBranchCheck_sound (cuts:=cuts.map GeoWordCut.toWordCut) h16 hp hb
  simp only [geoSharedBranchCheck,sharedBlockBranchCheck,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at *
  obtain ⟨⟨⟨⟨hpos,hZ⟩,hc⟩,hg⟩,hu⟩:=h
  refine ⟨⟨⟨⟨hpos,hZ⟩,?_⟩,hg⟩,hu⟩
  intro G hG
  rw [Array.toList_map] at hG
  obtain ⟨C,hC,rfl⟩:=List.mem_map.mp hG
  exact geoSharedWordCutCheck_sound hn (hc C hC)

inductive GeoSharedRule where
  | other (r : Rule)
  | grouped (Z : PackedTopo) (cuts : Array GeoWordCut) (groups : List GroupLink)
      (reps : List (ℕ×ℕ)) (classes : Array ℕ) (cover : ℕ)

def geoSharedLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : GeoSharedRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped Z cuts groups reps cls cover =>
      geoSharedBranchCheck L BL c.word c.k c.b Z cuts groups
        (reps.map (fun (i,j)=>(pickFin hn i,pickFin hn j)))
        (fun i=>pickFin hn cls[i.val]!) cover
  else false

theorem geoSharedLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : GeoSharedRule)
    (hp:WordLookupSound L) (hb:CacheLookupSound BL) (h:geoSharedLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [geoSharedLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r =>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped Z cuts groups reps cls cover =>
      exact geoSharedBranchCheck_sound hn h16 hp hb h
  · simp [geoSharedLookupStep,hn] at h

def checkedGeoSharedStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedCacheBatch) (c : WordClaim) (r : GeoSharedRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : geoSharedLookupStep (dataLookup data) (localCacheLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,geoSharedLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localCacheLookup_sound batches) h⟩

#print axioms checkedGeoSharedStepPure
end SelectionProjection.Certificate.WideGeneral
