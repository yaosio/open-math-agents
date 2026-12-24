import WitnessNoXY
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def witnessExtraCutCheck {n m:ℕ} (P:ℕ) (C:CutData n m) (charge extra:ℕ) (ds us:Array ℕ) : Bool :=
  if extra=0 then true
  else if charge=0 then
    witnessNoXYCheck P C ds us && decide (extra&&&deletedPairMask n C.d C.u=extra)
  else packedExtraCutCheck P C charge extra

theorem witnessExtra_toPacked {n m P charge extra:ℕ} {C:CutData n m} {ds us:Array ℕ}
    (h16:n≤16) (h:witnessExtraCutCheck P C charge extra ds us=true) :
    packedExtraCutCheck P C charge extra=true := by
  by_cases he:extra=0
  · simp [packedExtraCutCheck,he]
  · by_cases hc:charge=0
    · simp only [witnessExtraCutCheck,packedExtraCutCheck,if_neg he,if_pos hc,Bool.and_eq_true] at h ⊢
      exact ⟨witnessNoXY_toPacked h16 h.1,h.2⟩
    · simpa [witnessExtraCutCheck,he,hc] using h

def witnessGeoWordCutCheck (n P k b : ℕ) (Z : PackedTopo) (G : GeoWordCut) (ds us:Array ℕ) : Bool :=
  decide (G.geom.data.n=n) &&
  if G.charge=0 then
    if hn:0<n then
      let C:=(sharedCut Z G.toWordCut).cut.unpack hn
      popGeoZeroProjectionCheck P C k &&
      decide (G.kept=retainedWord n C.d C.u) &&
      witnessExtraCutCheck P C 0 G.extra ds us
    else false
  else sharedWordCutCheck n P k b Z G.toWordCut

theorem witnessGeoWordCut_toPop {n P k b:ℕ} {Z:PackedTopo} {G:GeoWordCut} {ds us:Array ℕ}
    (h16:n≤16) (h:witnessGeoWordCutCheck n P k b Z G ds us=true) :
    popGeoWordCutCheck n P k b Z G=true := by
  simp only [witnessGeoWordCutCheck,popGeoWordCutCheck,Bool.and_eq_true] at h ⊢
  refine ⟨h.1,?_⟩
  by_cases hc:G.charge=0
  · simp only [if_pos hc] at h ⊢
    by_cases hn:0<n
    · simp only [dif_pos hn,Bool.and_eq_true] at h ⊢
      exact ⟨h.2.1,witnessExtra_toPacked h16 h.2.2⟩
    · simpa [hn] using h.2
  · simpa [hc] using h.2

def witnessRankCutCheck (n P k b:ℕ) (Z:PackedTopo) (G:RankedGeoCut) (ds us:Array ℕ) : Bool :=
  witnessGeoWordCutCheck n P k b Z G.base ds us &&
  decide (G.rank=k-pop16 (G.base.toWordCut.cut.d&&&(2^n-1)) ∧ G.need=b-G.base.charge-1)

theorem witnessRankCut_toOld {n P k b:ℕ} {Z:PackedTopo} {G:RankedGeoCut} {ds us:Array ℕ}
    (h16:n≤16) (h:witnessRankCutCheck n P k b Z G ds us=true) :
    rankedGeoCutCheck n P k b Z G=true := by
  rw [←popRankCut_eq _ _ h16]
  simp only [witnessRankCutCheck,popRankCutCheck,Bool.and_eq_true] at h ⊢
  exact ⟨witnessGeoWordCut_toPop h16 h.1,h.2⟩

#print axioms witnessRankCut_toOld
end SelectionProjection.Certificate.WideGeneral
