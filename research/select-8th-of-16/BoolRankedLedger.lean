import RankedGeoLedger
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset
def boolRankedLinkCheck (L : WordLookup) (BL : CacheLookup)
    (n P k b : ℕ) (cuts : Array RankedGeoCut) (r : GroupLink) : Bool :=
  match cuts[r.cut]?,L r.ref,BL r.batch with
  | some G,some q,some B =>
    match B.lanes[r.lane]? with
    | none=>false
    | some a=>
      let C:=G.base.toWordCut
      (0<n) && (n≤16) && (0<C.cut.m) && (C.cut.m≤16) &&
        (r.lane<2^B.base.logSize) && (q.n==C.cut.m) && (G.rank<C.cut.m) &&
        (q.k==(if r.reverse then C.cut.m-1-G.rank else G.rank)) && (G.need≤q.b) &&
        (a.P==P) && (a.Q==q.oriented r.reverse) && (a.kept==C.kept) && (a.target==2^C.cut.m-1) && (a.extra==C.extra)
  | _,_,_=>false

theorem boolRankedLinkCheck_toOld {L : WordLookup} {BL : CacheLookup}
    {n P k b : ℕ} {cuts : Array RankedGeoCut} {r : GroupLink}
    (h : boolRankedLinkCheck L BL n P k b cuts r=true) :
    rankedGeoLinkCheck L BL n P k b cuts r=true := by
  unfold boolRankedLinkCheck at h
  unfold rankedGeoLinkCheck
  split at h
  · rename_i G q B hg hq hb
    rw [hg,hq,hb]
    cases ha:B.lanes[r.lane]? with
    | none=>simp [ha] at h
    | some a=>
      simp only [ha,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h ⊢
      aesop
  · contradiction

def boolRankedBranchCheck {n : ℕ} (hn:0<n) (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (Z : PackedTopo) (pivot : ℕ) (cuts : Array RankedGeoCut)
    (groups : List GroupLink) (cls : Fin n→Fin n) (mode : CoverageMode) : Bool :=
  decide (0<b) &&
  cuts.toList.all (rankedGeoCutCheck n P k b Z) &&
  groups.all (boolRankedLinkCheck L BL n P k b cuts) &&
  modeCheck hn P k Z pivot (groups.map (cachedLinkMask BL)) cls mode

theorem boolRankedBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {Z : PackedTopo} {pivot : ℕ} {cuts : Array RankedGeoCut}
    {groups : List GroupLink} {cls : Fin n→Fin n} {mode : CoverageMode}
    (hn:0<n) (h16:n≤16) (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL)
    (h:boolRankedBranchCheck hn L BL P k b Z pivot cuts groups cls mode=true) :
    Hard (wordMatrix n P) k b := by
  apply rankedDirectGeoBranchCheck_sound (mode:=mode) hn h16 hp hb
  simp only [boolRankedBranchCheck,rankedDirectGeoBranchCheck,Bool.and_eq_true,List.all_eq_true] at *
  exact ⟨⟨h.1.1,fun r hr=>boolRankedLinkCheck_toOld (h.1.2 r hr)⟩,h.2⟩

inductive BoolRankedRule where
  | other (r : Rule)
  | grouped (Z : PackedTopo) (pivot : ℕ) (cuts : Array RankedGeoCut)
      (groups : List GroupLink) (classes : Array ℕ) (mode : CoverageMode)

def boolRankedLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : BoolRankedRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped Z pivot cuts groups cls mode=>
      boolRankedBranchCheck hn L BL c.word c.k c.b Z pivot cuts groups
        (fun i=>pickFin hn cls[i.val]!) mode
  else false

theorem boolRankedLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : BoolRankedRule)
    (hp:WordLookupSound L) (hb:DiagonalCacheLookupSound BL) (h:boolRankedLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [boolRankedLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r=>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped Z pivot cuts groups cls mode=>
      exact boolRankedBranchCheck_sound hn h16 hp hb h
  · simp [boolRankedLookupStep,hn] at h

def checkedBoolRankedStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedDiagonalBatch) (c : WordClaim) (r : BoolRankedRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : boolRankedLookupStep (dataLookup data) (localDiagonalLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,boolRankedLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localDiagonalLookup_sound batches) h⟩

#print axioms checkedBoolRankedStepPure
end SelectionProjection.Certificate.WideGeneral
