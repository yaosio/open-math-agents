import SharedTopoCut
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

structure CutGeometry where
  n : ℕ
  m : ℕ
  d : ℕ
  u : ℕ
  keep : Array ℕ
  embed : Array ℕ

def CutGeometry.pack (G : CutGeometry) (z : Array ℕ) : PackedCut :=
  ⟨G.m,G.d,G.u,G.keep,G.embed,z⟩

def CutGeometry.check (G : CutGeometry) : Bool :=
  if hn:0<G.n then ((G.pack #[]).unpack hn).linearValidB else false

theorem CutGeometry.validAnyOrder {G : CutGeometry} (h:G.check=true)
    (hn:0<G.n) (z : Array ℕ) : ((G.pack z).unpack hn).valid := by
  have hv:((G.pack #[]).unpack hn).valid :=
    CutData.linearValidB_sound (by simpa [CutGeometry.check,hn] using h)
  exact hv

structure CheckedGeometry where
  data : CutGeometry
  sound : data.check=true

structure GeoWordCut where
  geom : CheckedGeometry
  z : Array ℕ
  charge : ℕ
  kept : ℕ
  extra : ℕ

def GeoWordCut.toWordCut (G : GeoWordCut) : WordCut :=
  ⟨G.geom.data.pack G.z,G.charge,G.kept,G.extra⟩

theorem GeoWordCut.valid {n : ℕ} {G : GeoWordCut} (hn:0<n) (h:G.geom.data.n=n) :
    (G.toWordCut.cut.unpack hn).valid := by
  subst n
  exact CutGeometry.validAnyOrder G.geom.sound hn G.z

#print axioms GeoWordCut.valid
end SelectionProjection.Certificate.WideGeneral
