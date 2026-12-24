import PackedBlockProjection
import DiagonalRouteFast
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

/-- Check the Boolean matrix product P² against P by one rectangle
per intermediate vertex. Diagonal bits simultaneously check irreflexivity. -/
def packedPosetCheck (n P : ℕ) : Bool :=
  let T:=transposeWord16 P
  decide (P&&&diagConst=0) &&
  allFin n (fun j=>
    let R:=fastRect (croppedRow n T j.val) (croppedRow n P j.val)
    decide (R&&&P=R))

theorem packedPosetCheck_sound {n P : ℕ} (h16:n≤16)
    (h:packedPosetCheck n P=true) : isPoset (wordMatrix n P)=true := by
  simp only [packedPosetCheck,Bool.and_eq_true,decide_eq_true_eq,allFin_iff] at h
  obtain ⟨hd,ht⟩:=h
  simp only [isPoset,Bool.and_eq_true,allFin_iff]
  constructor
  · intro i
    let i':Fin 16:=⟨i.val,i.isLt.trans_le h16⟩
    have hdiag:diagConst.testBit (16*i.val+i.val)=true:=by
      have hh:=diagConst_bit i' i'
      simpa [i'] using hh
    cases he:wordMatrix n P i i with
    | false=>rfl
    | true=>
      have hh:=(and_eq_zero_iff_bits _ _).mp hd (16*i.val+i.val) (show P.testBit _=true from he)
      simp [hdiag] at hh
  · intro i j l
    by_cases hij:wordMatrix n P i j=true
    · by_cases hjl:wordMatrix n P j l=true
      · have hT:(croppedRow n (transposeWord16 P) j.val).testBit i.val=true:=by
          rw [croppedRow_bit h16 j i,transposeWord_eq_dual h16]
          exact hij
        have hS:(croppedRow n P j.val).testBit l.val=true:=by
          rwa [croppedRow_bit h16 j l]
        have hbit:(fastRect (croppedRow n (transposeWord16 P) j.val)
            (croppedRow n P j.val)).testBit (16*i.val+l.val)=true:=by
          rw [fastRect_bit_fin h16 _ _ i l]
          simp [hT,hS]
        have hh:=(and_eq_left_iff_bits _ _).mp (ht j) _ hbit
        simp [hij,hjl,show wordMatrix n P i l=true from hh]
      · have he:wordMatrix n P j l=false:=Bool.eq_false_of_not_eq_true hjl
        simp [he]
    · have he:wordMatrix n P i j=false:=Bool.eq_false_of_not_eq_true hij
      simp [he]

#print axioms packedPosetCheck_sound
end SelectionProjection.Certificate.WideGeneral
