import ZeroCut
import BlockGuardedCut
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def blockProjectionZeroCheck {n m : ℕ} (rows : Array ℕ) (C : CutData n m)
    (k : ℕ) : Bool :=
  C.linearValidB &&
  permutationMaskCheck C.z &&
  allFin n (fun i=>
    if C.d.testBit i.val then
      allFin n (fun j=>!C.d.testBit j.val || !decode n rows i j || decide (C.z i<C.z j))
    else if C.u.testBit i.val then
      allFin n (fun j=>!C.u.testBit j.val || !decode n rows i j || decide (C.z i<C.z j))
    else true) &&
  allFin n (fun i=>C.d.testBit i.val || decide (rows[i.val]!&&&C.d=0)) &&
  allFin n (fun i=>!C.u.testBit i.val || decide (rows[i.val]!&&&C.u=rows[i.val]!)) &&
  decide (countFin n (fun i=>C.d.testBit i.val)≤k ∧ k<countFin n (fun i=>C.d.testBit i.val)+m)

theorem blockProjectionZeroCheck_sound {n m : ℕ} {rows : Array ℕ} {C : CutData n m}
    {k b : ℕ} (h:blockProjectionZeroCheck rows C k=true) :
    blockProjectionCheck rows C k b 0=true := by
  simp only [blockProjectionZeroCheck,blockProjectionCheck,Bool.and_eq_true,decide_eq_true_eq,
    Nat.zero_le, and_true] at *
  exact h

def fastBlockProjectionCheck {n m : ℕ} (rows : Array ℕ) (C : CutData n m)
    (k b c : ℕ) : Bool :=
  if c=0 then blockProjectionZeroCheck rows C k else blockProjectionCheck rows C k b c

theorem fastBlockProjectionCheck_sound {n m : ℕ} {rows : Array ℕ} {C : CutData n m}
    {k b c : ℕ} (h:fastBlockProjectionCheck rows C k b c=true) :
    blockProjectionCheck rows C k b c=true := by
  by_cases hc:c=0
  · subst c
    exact blockProjectionZeroCheck_sound (by simpa [fastBlockProjectionCheck] using h)
  · simpa [fastBlockProjectionCheck,hc] using h

def extraCutCheck {n m : ℕ} (P : Matrix n) (C : CutData n m)
    (charge extra : ℕ) : Bool :=
  if extra=0 then true
  else if charge=0 then
    allFin n (fun i=>!C.xB P i && !C.yB P i) &&
    decide (extra&&&deletedPairMask n C.d C.u=extra)
  else allFin n (fun i=>allFin n (fun j=>
    !extra.testBit (16*i.val+j.val) || C.extraGuardB P i j))

theorem extraCutCheck_sound {n m : ℕ} {P : Matrix n} {C : CutData n m}
    {charge extra : ℕ} (h16:n≤16) (hv:C.valid)
    (h:extraCutCheck P C charge extra=true) :
    ∀ i j:Fin n,extra.testBit (16*i.val+j.val)=true → C.extraGuardB P i j=true := by
  intro i j hbit
  by_cases he:extra=0
  · simp [he] at hbit
  · by_cases hc:charge=0
    · simp only [extraCutCheck,if_neg he,if_pos hc,Bool.and_eq_true,allFin_iff,
        Bool.not_eq_true',decide_eq_true_eq] at h
      obtain ⟨hxy,he'⟩:=h
      have hd:=(and_eq_left_iff_bits _ _).mp he' _ hbit
      exact zeroCutExtra hv (fun i=>(hxy i).1) (fun i=>(hxy i).2)
        (deletedPairMask_sound h16 i j hd)
    · simp only [extraCutCheck,if_neg he,if_neg hc,allFin_iff] at h
      simpa [hbit] using h i j

def fastBlockWordCutCheck (n P k b : ℕ) (G : WordCut) : Bool :=
  if hn:0<n then
    let C:=G.cut.unpack hn
    fastBlockProjectionCheck (wordRows n P) C k b G.charge &&
    decide (G.kept=retainedWord n C.d C.u) &&
    extraCutCheck (wordMatrix n P) C G.charge G.extra
  else false

theorem fastBlockWordCutCheck_sound {n P k b : ℕ} {G : WordCut}
    (hn:0<n) (h16:n≤16) (h:fastBlockWordCutCheck n P k b G=true) :
    BlockProjectionValid (wordMatrix n P) (G.cut.unpack hn) k b G.charge ∧
    (∀ i:Fin n,G.kept.testBit i.val=true → ∃ j,(G.cut.unpack hn).keep i=some j) ∧
    (∀ j:Fin G.cut.m,G.kept.testBit ((G.cut.unpack hn).embed j).val=true) ∧
    ∀ i j:Fin n,G.extra.testBit (16*i.val+j.val)=true →
      (G.cut.unpack hn).extraGuardB (wordMatrix n P) i j=true := by
  simp only [fastBlockWordCutCheck,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hcut,hs⟩,he⟩:=h
  have hc:=blockProjectionCheck_valid (fastBlockProjectionCheck_sound hcut)
  rw [wordRows_eq h16] at hc
  have hv:=hc.1
  let K:=G.cut.unpack hn
  let C:=K.toCut hv
  refine ⟨hc,?_,?_,extraCutCheck_sound h16 hv he⟩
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

#print axioms fastBlockWordCutCheck_sound
end SelectionProjection.Certificate.WideGeneral
