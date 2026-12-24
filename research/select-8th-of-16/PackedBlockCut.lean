import PackedBlockProjection
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset
def packedBlockWordCutCheck (n P k b : ℕ) (G : WordCut) : Bool :=
  if hn:0<n then
    let C:=G.cut.unpack hn
    packedBlockProjectionCheck P C k b G.charge &&
    decide (G.kept=retainedWord n C.d C.u) &&
    packedExtraCutCheck P C G.charge G.extra
  else false

theorem packedBlockWordCutCheck_sound {n P k b : ℕ} {G : WordCut}
    (hn:0<n) (h16:n≤16) (h:packedBlockWordCutCheck n P k b G=true) :
    BlockProjectionValid (wordMatrix n P) (G.cut.unpack hn) k b G.charge ∧
    (∀ i:Fin n,G.kept.testBit i.val=true → ∃ j,(G.cut.unpack hn).keep i=some j) ∧
    (∀ j:Fin G.cut.m,G.kept.testBit ((G.cut.unpack hn).embed j).val=true) ∧
    ∀ i j:Fin n,G.extra.testBit (16*i.val+j.val)=true →
      (G.cut.unpack hn).extraGuardB (wordMatrix n P) i j=true := by
  simp only [packedBlockWordCutCheck,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hcut,hs⟩,he⟩:=h
  have hc:=packedBlockProjectionCheck_sound h16 hcut
  have hv:=hc.1
  let K:=G.cut.unpack hn
  let C:=K.toCut hv
  refine ⟨hc,?_,?_,packedExtraCutCheck_sound h16 hv he⟩
  · intro i hi
    rw [hs,retainedWord_correct] at hi
    have ⟨hd,hu⟩ : K.d.testBit i.val=false ∧ K.u.testBit i.val=false := by simpa [K] using hi
    have hD:i∉C.D := by simp [C,K,CutData.toCut,maskSet,hd]
    have hU:i∉C.U := by simp [C,K,CutData.toCut,maskSet,hu]
    have hh:=C.retained i |>.mpr ⟨hD,hU⟩
    cases hj:K.keep i
    · exact False.elim (hh hj)
    · exact ⟨_,rfl⟩
  · intro j
    have ⟨hD,hU⟩:=C.some_outside (C.ret j)
    have hd : K.d.testBit (K.embed j).val=false := by
      cases h:K.d.testBit (K.embed j).val
      · rfl
      · exact False.elim (hD (by simpa [C,K,CutData.toCut,maskSet] using h))
    have hu : K.u.testBit (K.embed j).val=false := by
      cases h:K.u.testBit (K.embed j).val
      · rfl
      · exact False.elim (hU (by simpa [C,K,CutData.toCut,maskSet] using h))
    rw [hs,retainedWord_correct]
    change (!(K.d.testBit (K.embed j).val || K.u.testBit (K.embed j).val))=true
    simp [hd,hu]

#print axioms packedBlockWordCutCheck_sound
end SelectionProjection.Certificate.WideGeneral
