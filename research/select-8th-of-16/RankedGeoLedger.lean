import DirectGeoLedger
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

structure RankedGeoCut where
  base : GeoWordCut
  rank : ℕ
  need : ℕ

def rankedGeoCutCheck (n P k b : ℕ) (Z : PackedTopo) (G : RankedGeoCut) : Bool :=
  geoSharedWordCutCheck n P k b Z G.base &&
  decide (G.rank=k-(maskSet n G.base.toWordCut.cut.d).card ∧
    G.need=b-G.base.charge-1)

def rankedGeoLinkCheck (L : WordLookup) (BL : CacheLookup)
    (n P k b : ℕ) (cuts : Array RankedGeoCut) (r : GroupLink) : Bool :=
  match cuts[r.cut]?,L r.ref,BL r.batch with
  | some G,some q,some B =>
    match B.lanes[r.lane]? with
    | none=>false
    | some a=>
      let C:=G.base.toWordCut
      decide (0<n ∧ n≤16 ∧ 0<C.cut.m ∧ C.cut.m≤16 ∧
        r.lane<2^B.base.logSize ∧ q.n=C.cut.m ∧ G.rank<C.cut.m ∧
        q.k=(if r.reverse then C.cut.m-1-G.rank else G.rank) ∧ G.need≤q.b ∧
        a.P=P ∧ a.Q=q.oriented r.reverse ∧ a.kept=C.kept ∧ a.target=2^C.cut.m-1 ∧ a.extra=C.extra)
  | _,_,_=>false

theorem rankedGeoLinkCheck_sound {L : WordLookup} {BL : CacheLookup}
    {n P k b : ℕ} {Z : PackedTopo} {cuts : Array RankedGeoCut} {r : GroupLink}
    (hc:∀ G∈cuts,rankedGeoCutCheck n P k b Z G=true)
    (h:rankedGeoLinkCheck L BL n P k b cuts r=true) :
    diagPivotSharedLinkCheck L BL n P k b (((cuts.map RankedGeoCut.base).map GeoWordCut.toWordCut).map (sharedCut Z)) r=true := by
  unfold rankedGeoLinkCheck at h
  split at h
  · rename_i G q B hg hq hb
    cases ha:B.lanes[r.lane]? with
    | none=>simp [ha] at h
    | some a=>
      simp only [ha,decide_eq_true_eq] at h
      have hg':G∈cuts:=Array.mem_iff_getElem?.mpr ⟨r.cut,hg⟩
      have hh:=hc G hg'
      simp only [rankedGeoCutCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
      obtain ⟨_,hr,hn⟩:=hh
      unfold diagPivotSharedLinkCheck
      simp only [Array.getElem?_map,hg,Option.map_some,hq,hb,ha,decide_eq_true_eq]
      rw [hr,hn] at h
      by_cases he:G.base.charge=0
      · simpa [sharedCut,GeoWordCut.toWordCut,he] using h
      · simpa [sharedCut,GeoWordCut.toWordCut,he] using h
  · contradiction

def rankedDirectGeoBranchCheck {n : ℕ} (hn:0<n) (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (Z : PackedTopo) (pivot : ℕ) (cuts : Array RankedGeoCut)
    (groups : List GroupLink) (cls : Fin n→Fin n) (mode : CoverageMode) : Bool :=
  decide (0<b) &&
  cuts.toList.all (rankedGeoCutCheck n P k b Z) &&
  groups.all (rankedGeoLinkCheck L BL n P k b cuts) &&
  modeCheck hn P k Z pivot (groups.map (cachedLinkMask BL)) cls mode

theorem rankedDirectGeoBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {Z : PackedTopo} {pivot : ℕ} {cuts : Array RankedGeoCut}
    {groups : List GroupLink} {cls : Fin n→Fin n} {mode : CoverageMode}
    (hn:0<n) (h16:n≤16) (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL)
    (h:rankedDirectGeoBranchCheck hn L BL P k b Z pivot cuts groups cls mode=true) :
    Hard (wordMatrix n P) k b := by
  apply directGeoBranchCheck_sound (cuts:=cuts.map RankedGeoCut.base) hn h16 hp hb
  simp only [rankedDirectGeoBranchCheck,directGeoBranchCheck,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true] at *
  obtain ⟨⟨⟨hpos,hcuts⟩,hg⟩,hu⟩:=h
  refine ⟨⟨⟨hpos,?_⟩,?_⟩,hu⟩
  · intro G hG
    rw [Array.toList_map] at hG
    obtain ⟨C,hC,rfl⟩:=List.mem_map.mp hG
    have hh:=hcuts C hC
    simp only [rankedGeoCutCheck,Bool.and_eq_true] at hh
    exact hh.1
  · intro r hr
    exact rankedGeoLinkCheck_sound (fun G hG=>hcuts G (by simpa using hG)) (hg r hr)

inductive RankedDirectGeoRule where
  | other (r : Rule)
  | grouped (Z : PackedTopo) (pivot : ℕ) (cuts : Array RankedGeoCut)
      (groups : List GroupLink) (classes : Array ℕ) (mode : CoverageMode)

def rankedDirectGeoLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : RankedDirectGeoRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped Z pivot cuts groups cls mode=>
      rankedDirectGeoBranchCheck hn L BL c.word c.k c.b Z pivot cuts groups
        (fun i=>pickFin hn cls[i.val]!) mode
  else false

theorem rankedDirectGeoLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : RankedDirectGeoRule)
    (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL) (h:rankedDirectGeoLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [rankedDirectGeoLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r=>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped Z pivot cuts groups cls mode=>
      exact rankedDirectGeoBranchCheck_sound hn h16 hp hb h
  · simp [rankedDirectGeoLookupStep,hn] at h

def checkedRankedGeoStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedDiagonalBatch) (c : WordClaim) (r : RankedDirectGeoRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : rankedDirectGeoLookupStep (dataLookup data) (localDiagonalLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,rankedDirectGeoLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localDiagonalLookup_sound batches) h⟩

#print axioms checkedRankedGeoStepPure
end SelectionProjection.Certificate.WideGeneral
