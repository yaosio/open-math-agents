import PackedNoXYWide
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def noXYWideExtraCheck {n m:ℕ} (P:ℕ) (C:CutData n m) (extra:ℕ) : Bool :=
  if extra=0 then true
  else packedNoXYWideCheck P C && decide (extra&&&deletedPairMask n C.d C.u=extra)

theorem noXYWideExtra_toPacked {n m P extra:ℕ} {C:CutData n m}
    (h16:n≤16) (h:noXYWideExtraCheck P C extra=true) :
    packedExtraCutCheck P C 0 extra=true := by
  by_cases he:extra=0
  · simp [packedExtraCutCheck,he]
  · simp only [noXYWideExtraCheck,packedExtraCutCheck,if_neg he,if_true,Bool.and_eq_true] at h ⊢
    exact ⟨packedNoXYWide_toPacked h16 h.1,h.2⟩

def noXYWideGeoCutCheck (n P k b:ℕ) (Z:PackedTopo) (G:GeoWordCut) : Bool :=
  decide (G.geom.data.n=n) &&
  if G.charge=0 then
    if hn:0<n then
      let C:=(sharedCut Z G.toWordCut).cut.unpack hn
      popGeoZeroProjectionCheck P C k &&
      decide (G.kept=retainedWord n C.d C.u) &&
      noXYWideExtraCheck P C G.extra
    else false
  else sharedWordCutCheck n P k b Z G.toWordCut

theorem noXYWideGeoCut_toPop {n P k b:ℕ} {Z:PackedTopo} {G:GeoWordCut}
    (h16:n≤16) (h:noXYWideGeoCutCheck n P k b Z G=true) :
    popGeoWordCutCheck n P k b Z G=true := by
  simp only [noXYWideGeoCutCheck,popGeoWordCutCheck,Bool.and_eq_true] at h ⊢
  refine ⟨h.1,?_⟩
  by_cases hc:G.charge=0
  · simp only [if_pos hc] at h ⊢
    by_cases hn:0<n
    · simp only [dif_pos hn,Bool.and_eq_true] at h ⊢
      exact ⟨h.2.1,noXYWideExtra_toPacked h16 h.2.2⟩
    · simpa [hn] using h.2
  · simpa [hc] using h.2

def noXYWideRankCutCheck (n P k b:ℕ) (Z:PackedTopo) (G:RankedGeoCut) : Bool :=
  noXYWideGeoCutCheck n P k b Z G.base &&
  decide (G.rank=k-pop16 (G.base.toWordCut.cut.d&&&(2^n-1)) ∧ G.need=b-G.base.charge-1)

theorem noXYWideRankCut_toOld {n P k b:ℕ} {Z:PackedTopo} {G:RankedGeoCut}
    (h16:n≤16) (h:noXYWideRankCutCheck n P k b Z G=true) :
    rankedGeoCutCheck n P k b Z G=true := by
  rw [←popRankCut_eq _ _ h16]
  simp only [noXYWideRankCutCheck,popRankCutCheck,Bool.and_eq_true] at h ⊢
  exact ⟨noXYWideGeoCut_toPop h16 h.1,h.2⟩

#print axioms noXYWideRankCut_toOld
end SelectionProjection.Certificate.WideGeneral
