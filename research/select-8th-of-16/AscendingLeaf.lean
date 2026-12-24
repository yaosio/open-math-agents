import AscendingTopo
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

theorem ascendingTopo_rank_base :
    ∀ n:Fin 16, ∀ i:Fin (n.val+1),
    (ascendingTopo (n.val+1)).rank (by omega) i=i := by decide +kernel

theorem ascendingTopo_rank {n:ℕ} (hn:0<n) (h16:n≤16) (i:Fin n) :
    (ascendingTopo n).rank hn i=i := by
  apply Fin.ext
  simp only [PackedTopo.rank,ascendingTopo]
  rw [getElem!_pos _ _ (by simpa using i.isLt)]
  simp [Nat.mod_eq_of_lt i.isLt]

def ascendingLeafCheck (n P k pivot : ℕ) : Bool :=
  if hn:0<n then
    let p:Fin n:=⟨pivot%n,Nat.mod_lt _ hn⟩
    let D:=croppedRow n (transposeWord16 P) p.val
    decide (n≤16 ∧ P&&&ascendingWord=P) &&
    decide (p.val=k ∧ predCount (wordMatrix n P) p<k) &&
    decide (P&&&fastRect (retainedWord n D 0) D=0)
  else false

theorem ascendingLeafCheck_sound {n P k pivot:ℕ}
    (h:ascendingLeafCheck n P k pivot=true) :
    minPivotLeafCheck n P k (ascendingTopo n) pivot=true := by
  by_cases hn:0<n
  · simp only [ascendingLeafCheck,minPivotLeafCheck,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨h16,hP⟩,hR⟩,hD⟩:=h
    refine ⟨⟨ascendingTopo_sound hn h16 hP,?_⟩,hD⟩
    rw [ascendingTopo_rank hn h16]
    exact hR
  · simp [ascendingLeafCheck,hn] at h

#print axioms ascendingLeafCheck_sound
end SelectionProjection.Certificate.WideGeneral
