import DiagPivotGeoLedger
import DirectRepCoverage
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

inductive CoverageMode where
  | direct (second : Array ℕ)
  | legacy (reps : List (ℕ×ℕ)) (cover : ℕ)

def modeCheck {n : ℕ} (hn:0<n) (P k : ℕ) (Z : PackedTopo) (pivot : ℕ)
    (words : List ℕ) (cls : Fin n→Fin n) (mode : CoverageMode) : Bool :=
  match mode with
  | .direct second=>
    directRepCoverageCheck P k Z pivot words cls (fun i=>pickFin hn second[i.val]!)
  | .legacy reps cover=>
    minPivotUnionCoverageCheck P k Z pivot words
      (reps.map fun (i,j)=>(pickFin hn i,pickFin hn j)) cls cover

theorem modeCheck_topo {n P k : ℕ} {Z : PackedTopo} {pivot : ℕ}
    {words : List ℕ} {cls : Fin n→Fin n} {mode : CoverageMode}
    (hn:0<n) (h:modeCheck hn P k Z pivot words cls mode=true) :
    packedTopoCheck n P Z=true := by
  cases mode with
  | direct second=>
    simp only [modeCheck] at h
    exact directRepCoverageCheck_topo hn h
  | legacy reps cover=>exact minPivotUnionCoverageCheck_topo hn h

theorem modeCheck_sound {n P k b : ℕ} {Z : PackedTopo} {pivot : ℕ}
    {words : List ℕ} {cls : Fin n→Fin n} {mode : CoverageMode}
    (hn:0<n) (h16:n≤16)
    (hw : ∀ w∈words, ∀ i j:Fin n,i≠j → w.testBit (16*i.val+j.val)=true →
      ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k (b+1))
    (h:modeCheck hn P k Z pivot words cls mode=true) :
    Hard (wordMatrix n P) k (b+1) := by
  cases mode with
  | direct second=>
    simp only [modeCheck] at h
    exact directRepCoverageCheck_sound h16 hw h
  | legacy reps cover=>exact minPivotUnionCoverageCheck_sound h16 hw h

def directGeoBranchCheck {n : ℕ} (hn:0<n) (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (Z : PackedTopo) (pivot : ℕ) (cuts : Array GeoWordCut)
    (groups : List GroupLink) (cls : Fin n→Fin n) (mode : CoverageMode) : Bool :=
  decide (0<b) &&
  cuts.toList.all (geoSharedWordCutCheck n P k b Z) &&
  groups.all (diagPivotSharedLinkCheck L BL n P k b ((cuts.map GeoWordCut.toWordCut).map (sharedCut Z))) &&
  modeCheck hn P k Z pivot (groups.map (cachedLinkMask BL)) cls mode

theorem directGeoBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {Z : PackedTopo} {pivot : ℕ} {cuts : Array GeoWordCut}
    {groups : List GroupLink} {cls : Fin n→Fin n} {mode : CoverageMode}
    (hn:0<n) (h16:n≤16) (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL)
    (h:directGeoBranchCheck hn L BL P k b Z pivot cuts groups cls mode=true) :
    Hard (wordMatrix n P) k b := by
  simp only [directGeoBranchCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hpos,hcuts⟩,hg⟩,hu⟩:=h
  have hZ:=modeCheck_topo hn hu
  have hc:∀ C∈(cuts.map GeoWordCut.toWordCut).map (sharedCut Z),∀ hn:0<n,BlockCutSound hn P k b C := by
    intro C hC hn
    obtain ⟨G,hG,rfl⟩:=Array.mem_map.mp hC
    obtain ⟨Q,hQ,rfl⟩:=Array.mem_map.mp hG
    exact sharedWordCutCheck_sound hn h16 hZ
      (geoSharedWordCutCheck_sound hn (hcuts Q (by simpa using hQ)))
  have he:b-1+1=b:=by omega
  have hf : ∀ w∈groups.map (cachedLinkMask BL), ∀ i j:Fin n,i≠j →
      w.testBit (16*i.val+j.val)=true →
      ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k (b-1+1) := by
    intro w hw i j hne hbit
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hw
    rw [he]
    exact diagPivotSharedLinkCheck_sound hp hb hc (hg r hr) i j hne hbit
  simpa only [he] using modeCheck_sound hn h16 hf hu

inductive DirectGeoRule where
  | other (r : Rule)
  | grouped (Z : PackedTopo) (pivot : ℕ) (cuts : Array GeoWordCut)
      (groups : List GroupLink) (classes : Array ℕ) (mode : CoverageMode)

def directGeoLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : DirectGeoRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped Z pivot cuts groups cls mode=>
      directGeoBranchCheck hn L BL c.word c.k c.b Z pivot cuts groups
        (fun i=>pickFin hn cls[i.val]!) mode
  else false

theorem directGeoLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : DirectGeoRule)
    (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL) (h:directGeoLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [directGeoLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r=>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped Z pivot cuts groups cls mode=>
      exact directGeoBranchCheck_sound hn h16 hp hb h
  · simp [directGeoLookupStep,hn] at h

def checkedDirectGeoStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedDiagonalBatch) (c : WordClaim) (r : DirectGeoRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : directGeoLookupStep (dataLookup data) (localDiagonalLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,directGeoLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localDiagonalLookup_sound batches) h⟩

#print axioms checkedDirectGeoStepPure
end SelectionProjection.Certificate.WideGeneral
