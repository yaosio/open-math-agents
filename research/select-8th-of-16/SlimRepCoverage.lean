import PackedRepCoverage
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

def slimRepCoverageCheck {n : ℕ} (P k : ℕ) (Z : PackedTopo) (pivot : ℕ)
    (words : List ℕ) (cls second : Fin n→Fin n) (R W PT WT : ℕ) : Bool :=
  minPivotLeafCheck n P k Z pivot &&
  decide (PT=transposeWord16 P ∧ WT=transposeWord16 W ∧ W=unionGroupMasks words) &&
  allFin n (fun i => if cls i==i then R.testBit i.val else
    let s:=second (cls i)
    !R.testBit i.val &&
    decide (croppedRow n P i.val=croppedRow n P (cls i).val ∧
      croppedRow n PT i.val=croppedRow n PT (cls i).val) &&
    (cls (cls i)==cls i) &&
    decide (s≠cls i ∧ cls s=cls i) && coveredPair W (cls i) s) &&
  decide (fastRect R R &&& (P ||| PT ||| W ||| WT ||| diagWord R) = fastRect R R)

theorem slimRepCoverageCheck_toPacked {n P k : ℕ} {Z : PackedTopo} {pivot : ℕ}
    {words : List ℕ} {cls second : Fin n→Fin n} {R W PT WT : ℕ}
    (h:slimRepCoverageCheck P k Z pivot words cls second R W PT WT=true) :
    packedRepCoverageCheck P k Z pivot words cls second R W=true := by
  simp only [slimRepCoverageCheck,Bool.and_eq_true,allFin_iff,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,⟨hPT,hWT,hW⟩⟩,hcls⟩,hcover⟩:=h
  simp only [packedRepCoverageCheck,Bool.and_eq_true,allFin_iff,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨hl,?_⟩,?_⟩,hW⟩,?_⟩,?_⟩,?_⟩
  · intro i
    by_cases hi:cls i=i
    · simp [hi,packedTwinCheck]
    · have hh:=hcls i
      simp only [hi,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
      simp only [packedTwinCheck,decide_eq_true_eq]
      exact hPT ▸ hh.1.1.1.2
  · intro i
    by_cases hi:cls i=i
    · simp [hi]
    · have hh:=hcls i
      simp only [hi,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
      exact beq_iff_eq.mp hh.1.1.2
  · intro i
    by_cases hi:cls i=i
    · simp [hi]
    · have hh:=hcls i
      simp only [hi,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
      have hi':i≠cls i:=Ne.symm hi
      simp only [hi',if_false,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨hh.1.2,hh.2⟩
  · intro i
    by_cases hi:cls i=i
    · simpa [hi] using hcls i
    · have hh:=hcls i
      simp only [hi,if_false,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at hh
      cases hr:R.testBit i.val <;> simp_all
  · simpa only [hPT,hWT] using hcover

#print axioms slimRepCoverageCheck_toPacked
end SelectionProjection.Certificate.WideGeneral
