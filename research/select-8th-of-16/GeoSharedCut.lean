import CutGeometry
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

theorem CutGeometry.linearValidAnyOrder {G : CutGeometry} (h:G.check=true)
    (hn:0<G.n) (z : Array ℕ) : ((G.pack z).unpack hn).linearValidB=true := by
  have hv:((G.pack #[]).unpack hn).linearValidB=true := by simpa [CutGeometry.check,hn] using h
  exact hv

def geomFreeZeroProjectionCheck {n m : ℕ} (P : ℕ) (C : CutData n m) (k : ℕ) : Bool :=
  decide (P&&&fastRect (retainedWord n C.d 0) C.d=0) &&
  decide (P&&&fastRect C.u (retainedWord n 0 C.u)=0) &&
  decide (countFin n (fun i=>C.d.testBit i.val)≤k ∧
    k<countFin n (fun i=>C.d.testBit i.val)+m)

theorem geomFreeZeroProjectionCheck_sound {n m P : ℕ} {C : CutData n m} {k : ℕ}
    (hv:C.linearValidB=true) (h:geomFreeZeroProjectionCheck P C k=true) :
    sharedZeroProjectionCheck P C k=true := by
  simp only [geomFreeZeroProjectionCheck,sharedZeroProjectionCheck,Bool.and_eq_true] at *
  exact ⟨⟨⟨hv,h.1.1⟩,h.1.2⟩,h.2⟩

def geoSharedWordCutCheck (n P k b : ℕ) (Z : PackedTopo) (G : GeoWordCut) : Bool :=
  decide (G.geom.data.n=n) &&
  if G.charge=0 then
    if hn:0<n then
      let C:=(sharedCut Z G.toWordCut).cut.unpack hn
      geomFreeZeroProjectionCheck P C k &&
      decide (G.kept=retainedWord n C.d C.u) &&
      packedExtraCutCheck P C 0 G.extra
    else false
  else sharedWordCutCheck n P k b Z G.toWordCut

theorem geoSharedWordCutCheck_sound {n P k b : ℕ} {Z : PackedTopo} {G : GeoWordCut}
    (hn:0<n) (h:geoSharedWordCutCheck n P k b Z G=true) :
    sharedWordCutCheck n P k b Z G.toWordCut=true := by
  simp only [geoSharedWordCutCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hN,h⟩:=h
  by_cases hc:G.charge=0
  · subst n
    simp only [if_pos hc,dif_pos hn,Bool.and_eq_true] at h
    have hgeom:=CutGeometry.linearValidAnyOrder G.geom.sound hn Z.z
    have hc':G.toWordCut.charge=0:=hc
    have hv:((sharedCut Z G.toWordCut).cut.unpack hn).linearValidB=true := by
      rw [sharedCut,if_pos hc']
      exact hgeom
    rw [sharedWordCutCheck,if_pos hc',dif_pos hn]
    simp only [Bool.and_eq_true]
    exact ⟨⟨geomFreeZeroProjectionCheck_sound hv h.1.1,h.1.2⟩,h.2⟩
  · simpa [hc] using h

#print axioms geoSharedWordCutCheck_sound
end SelectionProjection.Certificate.WideGeneral
