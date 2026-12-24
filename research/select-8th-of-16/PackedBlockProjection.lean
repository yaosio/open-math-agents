import PackedNoXY
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

theorem fastRect_bit_fin {n : ℕ} (h16:n≤16) (S T : ℕ) (i j:Fin n) :
    (fastRect S T).testBit (16*i.val+j.val)=(S.testBit i.val && T.testBit j.val) := by
  rw [fastRect_eq]
  exact rectWord_bit S T ⟨i.val,i.isLt.trans_le h16⟩ ⟨j.val,j.isLt.trans_le h16⟩

def packedBlockProjectionCheck {n m : ℕ} (P : ℕ) (C : CutData n m)
    (k b c : ℕ) : Bool :=
  C.linearValidB &&
  permutationMaskCheck C.z &&
  allFin n (fun i=>
    if C.d.testBit i.val then
      allFin n (fun j=>!C.d.testBit j.val || !wordMatrix n P i j || decide (C.z i<C.z j))
    else if C.u.testBit i.val then
      allFin n (fun j=>!C.u.testBit j.val || !wordMatrix n P i j || decide (C.z i<C.z j))
    else true) &&
  decide (P&&&fastRect (retainedWord n C.d 0) C.d=0) &&
  decide (P&&&fastRect C.u (retainedWord n 0 C.u)=0) &&
  decide (countFin n (fun i=>C.d.testBit i.val)≤k ∧
    k<countFin n (fun i=>C.d.testBit i.val)+m ∧ c≤b) &&
  (if c=0 then true else decide (c≤C.xCount (wordMatrix n P)+C.yCount (wordMatrix n P)))

theorem packedBlockProjectionCheck_sound {n m P : ℕ} {C : CutData n m}
    {k b c : ℕ} (h16:n≤16) (h:packedBlockProjectionCheck P C k b c=true) :
    BlockProjectionValid (wordMatrix n P) C k b c := by
  simp only [packedBlockProjectionCheck,Bool.and_eq_true,allFin_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hv,hi⟩,hz⟩,hd⟩,hu⟩,hcount⟩,hcharge⟩:=h
  have hV:=CutData.linearValidB_sound hv
  refine ⟨hV,permutationMaskCheck_injective hi,?_,?_,?_,?_,?_,?_,hcount.2.2⟩
  · intro i j hp hb
    rcases hb with ⟨ha,hb⟩|⟨ha,hb⟩
    · have ha' : C.d.testBit i.val=true := by simpa [maskSet] using ha
      have hb' : C.d.testBit j.val=true := by simpa [maskSet] using hb
      have ht:=hz i
      simp only [ha',if_true] at ht
      have hj:=allFin_iff.mp ht j
      simpa [hb',show wordMatrix n P i j=true from hp] using hj
    · have ha' : C.u.testBit i.val=true := by simpa [maskSet] using ha
      have hb' : C.u.testBit j.val=true := by simpa [maskSet] using hb
      have hd' : C.d.testBit i.val=false := by
        cases he:C.d.testBit i.val
        · rfl
        · have hdi:i∈maskSet n C.d := by simpa [maskSet] using he
          exact False.elim (Finset.disjoint_left.mp hV.1 hdi ha)
      have ht:=hz i
      simp only [hd',if_false,ha',if_true] at ht
      have hj:=allFin_iff.mp ht j
      simpa [hb',show wordMatrix n P i j=true from hp] using hj
  · intro i j hp hj
    have hj':C.d.testBit j.val=true := by simpa [maskSet] using hj
    have hx:=(and_eq_zero_iff_bits _ _).mp hd (16*i.val+j.val) (show P.testBit (16*i.val+j.val)=true from hp)
    rw [fastRect_bit_fin h16 _ _ i j,retainedWord_correct] at hx
    simp [hj'] at hx
    simpa [maskSet] using hx
  · intro i j hp hi'
    have hi'':C.u.testBit i.val=true := by simpa [maskSet] using hi'
    have hx:=(and_eq_zero_iff_bits _ _).mp hu (16*i.val+j.val) (show P.testBit (16*i.val+j.val)=true from hp)
    rw [fastRect_bit_fin h16 _ _ i j,retainedWord_correct] at hx
    simp [hi''] at hx
    simpa [maskSet] using hx
  · simpa [countFin_eq,maskSet] using hcount.1
  · simpa [countFin_eq,maskSet] using hcount.2.1
  · by_cases hc:c=0
    · simp [hc]
    · rw [←CutData.xCount_eq,←CutData.yCount_eq]
      simpa [hc] using hcharge

def packedExtraCutCheck {n m : ℕ} (P : ℕ) (C : CutData n m) (charge extra : ℕ) : Bool :=
  if extra=0 then true
  else if charge=0 then
    packedNoXYCheck P C && decide (extra&&&deletedPairMask n C.d C.u=extra)
  else allFin n (fun i=>allFin n (fun j=>
    !extra.testBit (16*i.val+j.val) || C.extraGuardB (wordMatrix n P) i j))

theorem packedExtraCutCheck_sound {n m P : ℕ} {C : CutData n m}
    {charge extra : ℕ} (h16:n≤16) (hv:C.valid)
    (h:packedExtraCutCheck P C charge extra=true) :
    ∀ i j:Fin n,extra.testBit (16*i.val+j.val)=true → C.extraGuardB (wordMatrix n P) i j=true := by
  intro i j hbit
  by_cases he:extra=0
  · simp [he] at hbit
  · by_cases hc:charge=0
    · simp only [packedExtraCutCheck,if_neg he,if_pos hc,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨hxy,he'⟩:=h
      have hxy':=packedNoXYCheck_sound h16 hxy
      have hd:=(and_eq_left_iff_bits _ _).mp he' _ hbit
      exact zeroCutExtra hv (fun i=>(hxy' i).1) (fun i=>(hxy' i).2)
        (deletedPairMask_sound h16 i j hd)
    · simp only [packedExtraCutCheck,if_neg he,if_neg hc,allFin_iff] at h
      simpa [hbit] using h i j

#print axioms packedBlockProjectionCheck_sound
#print axioms packedExtraCutCheck_sound
end SelectionProjection.Certificate.WideGeneral
