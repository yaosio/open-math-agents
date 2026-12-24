import PackedTopoOrder
import SparseBlockCut
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def sharedCut (Z : PackedTopo) (G : WordCut) : WordCut :=
  if G.charge=0 then {G with cut:={G.cut with z:=Z.z}} else G

def sharedZeroProjectionCheck {n m : ℕ} (P : ℕ) (C : CutData n m) (k : ℕ) : Bool :=
  C.linearValidB &&
  decide (P&&&fastRect (retainedWord n C.d 0) C.d=0) &&
  decide (P&&&fastRect C.u (retainedWord n 0 C.u)=0) &&
  decide (countFin n (fun i=>C.d.testBit i.val)≤k ∧
    k<countFin n (fun i=>C.d.testBit i.val)+m)

theorem sharedZeroProjectionCheck_sound {n m P : ℕ} {C : CutData n m} {k b : ℕ}
    (h16:n≤16) (hzi:Function.Injective C.z)
    (hzp:∀ i j,rel (wordMatrix n P) i j → C.z i<C.z j)
    (h:sharedZeroProjectionCheck P C k=true) :
    BlockProjectionValid (wordMatrix n P) C k b 0 := by
  simp only [sharedZeroProjectionCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv,hd⟩,hu⟩,hcount⟩:=h
  refine ⟨CutData.linearValidB_sound hv,hzi,fun i j h _=>hzp i j h,?_,?_,?_,?_,Nat.zero_le _,Nat.zero_le _⟩
  · intro i j hp hj
    have hj':C.d.testBit j.val=true := by simpa [maskSet] using hj
    have hx:=(and_eq_zero_iff_bits _ _).mp hd (16*i.val+j.val) (show P.testBit (16*i.val+j.val)=true from hp)
    rw [fastRect_bit_fin h16 _ _ i j,retainedWord_correct] at hx
    simp [hj'] at hx
    simpa [maskSet] using hx
  · intro i j hp hi
    have hi':C.u.testBit i.val=true := by simpa [maskSet] using hi
    have hx:=(and_eq_zero_iff_bits _ _).mp hu (16*i.val+j.val) (show P.testBit (16*i.val+j.val)=true from hp)
    rw [fastRect_bit_fin h16 _ _ i j,retainedWord_correct] at hx
    simp [hi'] at hx
    simpa [maskSet] using hx
  · simpa [countFin_eq,maskSet] using hcount.1
  · simpa [countFin_eq,maskSet] using hcount.2

abbrev BlockCutSound {n : ℕ} (hn:0<n) (P k b : ℕ) (G : WordCut) :=
  BlockProjectionValid (wordMatrix n P) (G.cut.unpack hn) k b G.charge ∧
    (∀ i:Fin n,G.kept.testBit i.val=true → ∃ j,(G.cut.unpack hn).keep i=some j) ∧
    (∀ j:Fin G.cut.m,G.kept.testBit ((G.cut.unpack hn).embed j).val=true) ∧
    ∀ i j:Fin n,G.extra.testBit (16*i.val+j.val)=true →
      (G.cut.unpack hn).extraGuardB (wordMatrix n P) i j=true

def sharedWordCutCheck (n P k b : ℕ) (Z : PackedTopo) (G : WordCut) : Bool :=
  if G.charge=0 then
    if hn:0<n then
      let C:=(sharedCut Z G).cut.unpack hn
      sharedZeroProjectionCheck P C k &&
      decide (G.kept=retainedWord n C.d C.u) &&
      packedExtraCutCheck P C 0 G.extra
    else false
  else sparseBlockWordCutCheck n P k b G

theorem sharedWordCutCheck_sound {n P k b : ℕ} {Z : PackedTopo} {G : WordCut}
    (hn:0<n) (h16:n≤16) (hZ:packedTopoCheck n P Z=true)
    (h:sharedWordCutCheck n P k b Z G=true) :
    BlockCutSound hn P k b (sharedCut Z G) := by
  by_cases hc:G.charge=0
  · simp only [sharedWordCutCheck,if_pos hc,dif_pos hn] at h
    obtain ⟨⟨hcut,hs⟩,he⟩:=by simpa only [Bool.and_eq_true,decide_eq_true_eq] using h
    let K:=(sharedCut Z G).cut.unpack hn
    have hz:K.z=Z.rank hn:=by
      funext i
      simp [K,sharedCut,hc,PackedCut.unpack,PackedTopo.rank]
    obtain ⟨hi,hp⟩:=packedTopoCheck_sound hn h16 hZ
    have hvalid:BlockProjectionValid (wordMatrix n P) K k b 0 :=
      sharedZeroProjectionCheck_sound h16 (hz.symm ▸ hi) (hz.symm ▸ hp) hcut
    have hv:=hvalid.1
    let C:=K.toCut hv
    have hcharge:(sharedCut Z G).charge=0:=by simp [sharedCut,hc]
    have hkept:(sharedCut Z G).kept=G.kept:=by simp [sharedCut,hc]
    have hex:(sharedCut Z G).extra=G.extra:=by simp [sharedCut,hc]
    unfold BlockCutSound
    rw [hcharge,hkept,hex]
    refine ⟨hvalid,?_,?_,packedExtraCutCheck_sound h16 hv he⟩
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
        cases ht:K.d.testBit (K.embed j).val
        · rfl
        · exact False.elim (hD (by simpa [C,K,CutData.toCut,maskSet] using ht))
      have hu : K.u.testBit (K.embed j).val=false := by
        cases ht:K.u.testBit (K.embed j).val
        · rfl
        · exact False.elim (hU (by simpa [C,K,CutData.toCut,maskSet] using ht))
      rw [hs,retainedWord_correct]
      change (!(K.d.testBit (K.embed j).val || K.u.testBit (K.embed j).val))=true
      simp [hd,hu]
  · simpa [sharedCut,hc] using sparseBlockWordCutCheck_sound hn h16 (by simpa [sharedWordCutCheck,hc] using h)

#print axioms sharedWordCutCheck_sound
end SelectionProjection.Certificate.WideGeneral
