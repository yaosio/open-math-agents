import DirectRepCoverage
import DiagonalRouteFast
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

def packedRepCoverageCheck {n : ℕ} (P k : ℕ) (Z : PackedTopo) (pivot : ℕ)
    (words : List ℕ) (cls second : Fin n→Fin n) (R W : ℕ) : Bool :=
  minPivotLeafCheck n P k Z pivot &&
  allFin n (fun i=>packedTwinCheck P i (cls i)) &&
  allFin n (fun i=>cls (cls i)==cls i) &&
  decide (W=unionGroupMasks words) &&
  allFin n (fun i=>if i==cls i then true else
    let s:=second (cls i)
    decide (s≠cls i ∧ cls s=cls i) && coveredPair W (cls i) s) &&
  allFin n (fun i=>R.testBit i.val==(cls i==i)) &&
  decide (fastRect R R &&& (P ||| transposeWord16 P ||| W ||| transposeWord16 W ||| diagWord R) = fastRect R R)

theorem packedRepCoverageCheck_toDirect {n P k : ℕ} {Z : PackedTopo} {pivot : ℕ}
    {words : List ℕ} {cls second : Fin n→Fin n} {R W : ℕ} (h16:n≤16)
    (h:packedRepCoverageCheck P k Z pivot words cls second R W=true) :
    directRepCoverageCheck P k Z pivot words cls second=true := by
  simp only [packedRepCoverageCheck,Bool.and_eq_true,allFin_iff,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hl,htwin⟩,hfix⟩,hW⟩,hsecond⟩,hR⟩,hcover⟩:=h
  simp only [directRepCoverageCheck,Bool.and_eq_true,allFin_iff,beq_iff_eq,
    List.all_eq_true,List.mem_filter,List.mem_finRange,true_and]
  refine ⟨⟨⟨⟨hl,htwin⟩,hfix⟩,?_⟩,?_⟩
  · simpa only [hW] using hsecond
  · intro i hi j hj
    have hRi:R.testBit i.val=true:=by simp [hR i,hi]
    have hRj:R.testBit j.val=true:=by simp [hR j,hj]
    have hr:(fastRect R R).testBit (16*i.val+j.val)=true:=by
      rw [fastRect_bit_fin h16]
      simp [hRi,hRj]
    have hc: (P ||| transposeWord16 P ||| W ||| transposeWord16 W ||| diagWord R).testBit (16*i.val+j.val)=true:=
      (and_eq_left_iff_bits _ _).mp hcover _ hr
    have tx (x:ℕ) : (transposeWord16 x).testBit (16*i.val+j.val)=x.testBit (16*j.val+i.val):=
      transposeWord16_bit x ⟨i.val,i.isLt.trans_le h16⟩ ⟨j.val,j.isLt.trans_le h16⟩
    have dx: (diagWord R).testBit (16*i.val+j.val)= (R.testBit i.val && decide (i=j)) := by
      have h:=diagWord_bit R ⟨i.val,i.isLt.trans_le h16⟩ ⟨j.val,j.isLt.trans_le h16⟩
      simpa only [Fin.mk.injEq,Fin.val_inj] using h
    by_cases he:i=j
    · simp [he]
    · simp only [Nat.testBit_or,tx,dx,he,decide_false,Bool.and_false,Bool.or_false,Bool.or_eq_true] at hc
      rw [←hW]
      simp only [coveredPair,wordMatrix,Bool.or_eq_true]
      rcases hc with ((hp|hp)|hp)|hp
      · simp [hp]
      · simp [hp]
      · simp [hp]
      · simp [hp]

#print axioms packedRepCoverageCheck_toDirect
end SelectionProjection.Certificate.WideGeneral
