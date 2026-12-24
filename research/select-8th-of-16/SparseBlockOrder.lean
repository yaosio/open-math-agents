import PackedBlockProjection
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def blockOrderCheck {n m : ℕ} (P : Matrix n) (C : CutData n m) : Bool :=
  let ds:=(List.finRange n).filter fun i=>C.d.testBit i.val
  let us:=(List.finRange n).filter fun i=>C.u.testBit i.val
  ds.all (fun i=>ds.all fun j=>!P i j || decide (C.z i<C.z j)) &&
  us.all (fun i=>us.all fun j=>!P i j || decide (C.z i<C.z j))

theorem blockOrderCheck_sound {n m : ℕ} {P : Matrix n} {C : CutData n m}
    (h:blockOrderCheck P C=true) :
    ∀ i j,rel P i j →
      (i∈maskSet n C.d ∧ j∈maskSet n C.d) ∨
      (i∈maskSet n C.u ∧ j∈maskSet n C.u) → C.z i<C.z j := by
  simp only [blockOrderCheck,Bool.and_eq_true,List.all_eq_true,List.mem_filter,List.mem_finRange,
    true_and] at h
  intro i j hp hcase
  rcases hcase with ⟨hi,hj⟩|⟨hi,hj⟩
  · have hi':C.d.testBit i.val=true:=by simpa [maskSet] using hi
    have hj':C.d.testBit j.val=true:=by simpa [maskSet] using hj
    simpa [show P i j=true from hp] using h.1 i hi' j hj'
  · have hi':C.u.testBit i.val=true:=by simpa [maskSet] using hi
    have hj':C.u.testBit j.val=true:=by simpa [maskSet] using hj
    simpa [show P i j=true from hp] using h.2 i hi' j hj'

def sparseBlockProjectionCheck {n m : ℕ} (P : ℕ) (C : CutData n m)
    (k b c : ℕ) : Bool :=
  C.linearValidB &&
  permutationMaskCheck C.z &&
  blockOrderCheck (wordMatrix n P) C &&
  decide (P&&&fastRect (retainedWord n C.d 0) C.d=0) &&
  decide (P&&&fastRect C.u (retainedWord n 0 C.u)=0) &&
  decide (countFin n (fun i=>C.d.testBit i.val)≤k ∧
    k<countFin n (fun i=>C.d.testBit i.val)+m ∧ c≤b) &&
  (if c=0 then true else decide (c≤C.xCount (wordMatrix n P)+C.yCount (wordMatrix n P)))

theorem sparseBlockProjectionCheck_sound {n m P : ℕ} {C : CutData n m}
    {k b c : ℕ} (h16:n≤16) (h:sparseBlockProjectionCheck P C k b c=true) :
    BlockProjectionValid (wordMatrix n P) C k b c := by
  simp only [sparseBlockProjectionCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hv,hi⟩,hz⟩,hd⟩,hu⟩,hcount⟩,hcharge⟩:=h
  have hV:=CutData.linearValidB_sound hv
  refine ⟨hV,permutationMaskCheck_injective hi,blockOrderCheck_sound hz,?_,?_,?_,?_,?_,hcount.2.2⟩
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

#print axioms sparseBlockProjectionCheck_sound
end SelectionProjection.Certificate.WideGeneral
