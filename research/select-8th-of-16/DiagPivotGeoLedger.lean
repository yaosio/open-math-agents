import GeoSharedCut
import DiagPivotSharedLedger
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def diagPivotGeoBranchCheck {n : ℕ} (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (Z : PackedTopo) (pivot : ℕ) (cuts : Array GeoWordCut) (groups : List GroupLink)
    (reps : List (Fin n×Fin n)) (cls : Fin n→Fin n) (cover : ℕ) : Bool :=
  decide (0<b) &&
  cuts.toList.all (geoSharedWordCutCheck n P k b Z) &&
  groups.all (diagPivotSharedLinkCheck L BL n P k b ((cuts.map GeoWordCut.toWordCut).map (sharedCut Z))) &&
  minPivotUnionCoverageCheck (n:=n) P k Z pivot (groups.map (cachedLinkMask BL)) reps cls cover

theorem diagPivotGeoBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {Z : PackedTopo} {pivot : ℕ} {cuts : Array GeoWordCut} {groups : List GroupLink}
    {reps : List (Fin n×Fin n)} {cls : Fin n→Fin n} {cover : ℕ}
    (hn:0<n) (h16:n≤16) (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL)
    (h:diagPivotGeoBranchCheck L BL P k b Z pivot cuts groups reps cls cover=true) :
    Hard (wordMatrix n P) k b := by
  apply diagPivotSharedBranchCheck_sound (cuts:=cuts.map GeoWordCut.toWordCut) hn h16 hp hb
  simp only [diagPivotGeoBranchCheck,diagPivotSharedBranchCheck,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at *
  obtain ⟨⟨⟨hpos,hc⟩,hg⟩,hu⟩:=h
  refine ⟨⟨⟨hpos,?_⟩,hg⟩,hu⟩
  intro G hG
  rw [Array.toList_map] at hG
  obtain ⟨C,hC,rfl⟩:=List.mem_map.mp hG
  exact geoSharedWordCutCheck_sound hn (hc C hC)

inductive DiagPivotGeoRule where
  | other (r : Rule)
  | grouped (Z : PackedTopo) (pivot : ℕ) (cuts : Array GeoWordCut) (groups : List GroupLink)
      (reps : List (ℕ×ℕ)) (classes : Array ℕ) (cover : ℕ)

def diagPivotGeoLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : DiagPivotGeoRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped Z pivot cuts groups reps cls cover =>
      diagPivotGeoBranchCheck L BL c.word c.k c.b Z pivot cuts groups
        (reps.map (fun (i,j)=>(pickFin hn i,pickFin hn j)))
        (fun i=>pickFin hn cls[i.val]!) cover
  else false

theorem diagPivotGeoLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : DiagPivotGeoRule)
    (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL) (h:diagPivotGeoLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [diagPivotGeoLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r =>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped Z pivot cuts groups reps cls cover =>
      exact diagPivotGeoBranchCheck_sound hn h16 hp hb h
  · simp [diagPivotGeoLookupStep,hn] at h

def checkedDiagPivotGeoStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedDiagonalBatch) (c : WordClaim) (r : DiagPivotGeoRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : diagPivotGeoLookupStep (dataLookup data) (localDiagonalLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,diagPivotGeoLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localDiagonalLookup_sound batches) h⟩

#print axioms checkedDiagPivotGeoStepPure
end SelectionProjection.Certificate.WideGeneral
