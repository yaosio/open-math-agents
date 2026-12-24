import AscendingLeaf
import DirectRepCoverage
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

def ascendingDirectCoverageCheck {n : ℕ} (P k pivot : ℕ)
    (words : List ℕ) (cls second : Fin n→Fin n) : Bool :=
  let W:=unionGroupMasks words
  ascendingLeafCheck n P k pivot &&
  allFin n (fun i=>if i==cls i then true else
    packedTwinCheck P i (cls i) &&
    (cls (cls i)==cls i) &&
    let s:=second (cls i)
    decide (s≠cls i ∧ cls s=cls i) && coveredPair W (cls i) s) &&
  let reps:=(List.finRange n).filter fun i=>cls i==i
  reps.all (fun i=>reps.all fun j=>
    if i==j || wordMatrix n P i j || wordMatrix n P j i then true
    else coveredPair W i j)

theorem ascendingDirectCoverageCheck_toOld {n P k pivot:ℕ}
    {words : List ℕ} {cls second : Fin n→Fin n}
    (h:ascendingDirectCoverageCheck P k pivot words cls second=true) :
    directRepCoverageCheck P k (ascendingTopo n) pivot words cls second=true := by
  simp only [ascendingDirectCoverageCheck,Bool.and_eq_true,allFin_iff,beq_iff_eq] at h
  obtain ⟨⟨hl,hcl⟩,hrep⟩:=h
  simp only [directRepCoverageCheck,Bool.and_eq_true,allFin_iff,beq_iff_eq]
  refine ⟨⟨⟨⟨ascendingLeafCheck_sound hl,?_⟩,?_⟩,?_⟩,hrep⟩
  · intro i
    by_cases hi:i=cls i
    · simp [←hi,packedTwinCheck]
    · have hh:=hcl i
      simp only [hi,if_false,Bool.and_eq_true] at hh
      exact hh.1.1
  · intro i
    by_cases hi:i=cls i
    · simp [←hi]
    · have hh:=hcl i
      simp only [hi,if_false,Bool.and_eq_true] at hh
      exact beq_iff_eq.mp hh.1.2
  · intro i
    by_cases hi:i=cls i
    · rw [if_pos hi]
    · have hh:=hcl i
      simp only [hi,if_false,Bool.and_eq_true] at hh ⊢
      exact hh.2

#print axioms ascendingDirectCoverageCheck_toOld
end SelectionProjection.Certificate.WideGeneral
