import RankedGeoLedger
import PopCount16
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def popGeoZeroProjectionCheck {n m : ℕ} (P : ℕ) (C : CutData n m) (k : ℕ) : Bool :=
  decide (P&&&fastRect (retainedWord n C.d 0) C.d=0) &&
  decide (P&&&fastRect C.u (retainedWord n 0 C.u)=0) &&
  let t:=pop16 (C.d&&&(2^n-1))
  decide (t≤k ∧ k<t+m)

theorem popGeoZero_eq {n m P k : ℕ} (C : CutData n m) (h16:n≤16) :
    popGeoZeroProjectionCheck P C k=geomFreeZeroProjectionCheck P C k := by
  simp only [popGeoZeroProjectionCheck,geomFreeZeroProjectionCheck,pop16_cropped_sound h16]

def popGeoWordCutCheck (n P k b : ℕ) (Z : PackedTopo) (G : GeoWordCut) : Bool :=
  decide (G.geom.data.n=n) &&
  if G.charge=0 then
    if hn:0<n then
      let C:=(sharedCut Z G.toWordCut).cut.unpack hn
      popGeoZeroProjectionCheck P C k &&
      decide (G.kept=retainedWord n C.d C.u) &&
      packedExtraCutCheck P C 0 G.extra
    else false
  else sharedWordCutCheck n P k b Z G.toWordCut

theorem popGeoWordCut_eq {n P k b : ℕ} (Z:PackedTopo) (G:GeoWordCut) (h16:n≤16) :
    popGeoWordCutCheck n P k b Z G=geoSharedWordCutCheck n P k b Z G := by
  unfold popGeoWordCutCheck geoSharedWordCutCheck
  split <;> try rfl
  split <;> try rfl
  dsimp only
  rw [popGeoZero_eq _ h16]

def popRankCutCheck (n P k b : ℕ) (Z : PackedTopo) (G : RankedGeoCut) : Bool :=
  popGeoWordCutCheck n P k b Z G.base &&
  decide (G.rank=k-pop16 (G.base.toWordCut.cut.d&&&(2^n-1)) ∧
    G.need=b-G.base.charge-1)

theorem popRankCut_eq {n P k b:ℕ} (Z:PackedTopo) (G:RankedGeoCut) (h16:n≤16) :
    popRankCutCheck n P k b Z G=rankedGeoCutCheck n P k b Z G := by
  simp only [popRankCutCheck,rankedGeoCutCheck,popGeoWordCut_eq _ _ h16,pop16_cropped_sound h16,countFin_eq,maskSet]
  rfl

#print axioms popRankCut_eq
end SelectionProjection.Certificate.WideGeneral
