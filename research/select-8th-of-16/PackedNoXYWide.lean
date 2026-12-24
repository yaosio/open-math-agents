import PopRankCut
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

/-- Parallel existential reduction over sixteen consecutive positions,
or sixteen row-strided positions, using four word operations. -/
def spreadOr (d : ℕ) : ℕ → ℕ → ℕ
  | 0,w=>w
  | s+1,w=>let v:=spreadOr d s w; v ||| (v >>> (d*2^s))

theorem spreadOr_bit (d s w i : ℕ) :
    (spreadOr d s w).testBit i=true ↔
      ∃ j:ℕ,j<2^s ∧ w.testBit (i+d*j)=true := by
  induction s generalizing i with
  | zero=>simp [spreadOr]
  | succ s ih =>
    simp only [spreadOr,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,hj,hb⟩|⟨j,hj,hb⟩)
      · exact ⟨j,by rw [pow_succ];omega,hb⟩
      · refine ⟨2^s+j,by rw [pow_succ];omega,?_⟩
        simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hb
    · rintro ⟨j,hj,hb⟩
      by_cases hj':j<2^s
      · exact Or.inl ⟨j,hj',hb⟩
      · have hsub:j-2^s<2^s:=by rw [pow_succ] at hj;omega
        refine Or.inr ⟨j-2^s,hsub,?_⟩
        have he:2^s+(j-2^s)=j:=by omega
        rw [←he] at hb
        simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hb

def packedNoXYWideCheck {n m : ℕ} (P : ℕ) (C : CutData n m) : Bool :=
  let D:=fastRect C.d 1
  let A:=spreadOr 1 4 (P&&&fastRect C.d (retainedWord n 0 C.u))
  let B:=spreadOr 16 4 (P&&&fastRect (retainedWord n C.d 0) C.u)
  decide (D&&&A=D ∧ C.u&&&B=C.u)

theorem packedNoXYWide_toPacked {n m P : ℕ} {C : CutData n m} (h16:n≤16)
    (h:packedNoXYWideCheck P C=true) : packedNoXYCheck P C=true := by
  simp only [packedNoXYWideCheck,decide_eq_true_eq] at h
  obtain ⟨hD,hU⟩:=h
  simp only [packedNoXYCheck,allFin_iff,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq]
  intro i
  constructor
  · cases hd:C.d.testBit i.val
    · exact Or.inl rfl
    · right
      have hi':i.val<16:=i.isLt.trans_le h16
      have hx:(fastRect C.d 1).testBit (16*i.val)=true:=by
        rw [show 16*i.val=16*i.val+0 by omega,fastRect_eq]
        simpa [hd] using (rectWord_bit C.d 1 ⟨i.val,hi'⟩ (0:Fin 16))
      have ha:=(and_eq_left_iff_bits _ _).mp hD _ hx
      obtain ⟨j,hj,hbit⟩:=(spreadOr_bit _ _ _ _).mp ha
      have hj16:j<16:=hj
      simp only [Nat.mul_comm 1,Nat.mul_one,Nat.testBit_and,Bool.and_eq_true] at hbit
      have hr:=hbit.2
      rw [fastRect_eq] at hr
      have hhR:=rectWord_bit C.d (retainedWord n 0 C.u) ⟨i.val,hi'⟩ ⟨j,hj16⟩
      change (rectWord C.d (retainedWord n 0 C.u)).testBit (16*i.val+j)=_ at hhR
      rw [hhR] at hr
      simp only [Bool.and_eq_true] at hr
      have hr':C.d.testBit i.val=true ∧ (retainedWord n 0 C.u).testBit j=true:=hr
      have hjn:j<n:=by
        have hh:=hr'.2
        unfold retainedWord at hh
        simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq] at hh
        exact hh.1
      let j':Fin n:=⟨j,hjn⟩
      have hU':C.u.testBit j=false:=by
        have hh:=hr'.2
        have hh':(retainedWord n 0 C.u).testBit j'.val=true:=hh
        rw [retainedWord_correct] at hh'
        simpa [j'] using hh'
      intro he
      have hp:wordMatrix n P i j'=true:=by simpa [wordMatrix,j'] using hbit.1
      have he':=(croppedRow_subset h16 i).mp he j' hp
      simpa [j',hU'] using he'
  · cases hu:C.u.testBit i.val
    · exact Or.inl rfl
    · right
      have ha:=(and_eq_left_iff_bits _ _).mp hU _ hu
      obtain ⟨j,hj,hbit⟩:=(spreadOr_bit _ _ _ _).mp ha
      have hj16:j<16:=hj
      rw [Nat.add_comm] at hbit
      simp only [Nat.testBit_and,Bool.and_eq_true] at hbit
      have hr:=hbit.2
      rw [fastRect_eq] at hr
      have hi':i.val<16:=i.isLt.trans_le h16
      have hhR:=rectWord_bit (retainedWord n C.d 0) C.u ⟨j,hj16⟩ ⟨i.val,hi'⟩
      change (rectWord (retainedWord n C.d 0) C.u).testBit (16*j+i.val)=_ at hhR
      rw [hhR] at hr
      simp only [Bool.and_eq_true] at hr
      have hr':(retainedWord n C.d 0).testBit j=true ∧ C.u.testBit i.val=true:=hr
      have hjn:j<n:=by
        have hh:=hr'.1
        unfold retainedWord at hh
        simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq] at hh
        exact hh.1
      let j':Fin n:=⟨j,hjn⟩
      have hD':C.d.testBit j=false:=by
        have hh:=hr'.1
        have hh':(retainedWord n C.d 0).testBit j'.val=true:=hh
        rw [retainedWord_correct] at hh'
        simpa [j'] using hh'
      intro he
      have hp:wordMatrix n P j' i=true:=by simpa [wordMatrix,j'] using hbit.1
      have ht:wordMatrix n (transposeWord16 P) i j'=true:=by rw [transposeWord_eq_dual h16];exact hp
      have he':=(croppedRow_subset h16 i).mp he j' ht
      simpa [j',hD'] using he'

#print axioms packedNoXYWide_toPacked
end SelectionProjection.Certificate.WideGeneral
