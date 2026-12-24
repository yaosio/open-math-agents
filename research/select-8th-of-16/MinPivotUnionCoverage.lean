import MinPivotLeaf
import RepCoverage
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

def minPivotUnionCoverageCheck {n : ℕ} (P k : ℕ) (Z : PackedTopo) (pivot : ℕ)
    (words : List ℕ) (reps : List (Fin n × Fin n))
    (cls : Fin n→Fin n) (cover : ℕ) : Bool :=
  let W:=unionGroupMasks words
  minPivotLeafCheck n P k Z pivot &&
  allFin n (fun i=>packedTwinCheck P i (cls i)) &&
  reps.all (fun (i,j)=>decide (i≠j) &&
    (W.testBit (16*i.val+j.val) || W.testBit (16*j.val+i.val))) &&
  decide (coverageMask cls reps=cover) &&
  representativeCoverageCheck (wordMatrix n P) cls cover

theorem minPivotUnionCoverageCheck_sound {n P k b : ℕ} {Z : PackedTopo} {pivot : ℕ}
    {words : List ℕ} {reps : List (Fin n × Fin n)} {cls : Fin n→Fin n} {cover : ℕ}
    (h16:n≤16) (hw : ∀ w∈words, ∀ i j : Fin n, i≠j → w.testBit (16*i.val+j.val)=true →
      ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k (b+1))
    (h : minPivotUnionCoverageCheck P k Z pivot words reps cls cover=true) :
    Hard (wordMatrix n P) k (b+1) := by
  simp only [minPivotUnionCoverageCheck,Bool.and_eq_true,List.all_eq_true,
    allFin_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl,hclass⟩,hr⟩,hcover⟩,hm⟩ := h
  have hclass' : ∀ i,Twins (wordMatrix n P) i (cls i) := fun i=>twinsB_sound (packedTwinCheck_sound h16 (hclass i))
  have hm':=representativeCoverageCheck_sound hclass' hm
  apply noSelection_of_forbidden_first (rel (wordMatrix n P)) k b (minPivotLeafCheck_sound h16 hl)
  intro i j hne hij hji
  have h0 : wordMatrix n P i j=false := by cases he:wordMatrix n P i j <;> simp_all [rel]
  have h1 : wordMatrix n P j i=false := by cases he:wordMatrix n P j i <;> simp_all [rel]
  have hh:=hm' i j
  simp [hne,h0,h1] at hh
  rw [←hcover] at hh
  obtain ⟨⟨u,v⟩,hmem,he⟩ := coverageMask_has (cls:=cls) (i:=i) (j:=j) (xs:=reps) hh
  have hpair:=hr (u,v) hmem
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at hpair
  obtain ⟨hneq,hbits⟩:=hpair
  have hf : ∀ a t : Tree n, ¬ selectsWithin (.cmp u v a t) (rel (wordMatrix n P)) k (b+1) := by
    rcases hbits with hbits|hbits
    · obtain ⟨w,hmem',hbit⟩:=unionGroupMasks_has hbits
      exact hw w hmem' u v hneq hbit
    · obtain ⟨w,hmem',hbit⟩:=unionGroupMasks_has hbits
      exact cmp_swap_forbidden hneq.symm (hw w hmem' v u hneq.symm hbit)
  rcases he with he|he
  · obtain ⟨ei,ej⟩:=classCode_eq (cls:=cls) (i:=i) (j:=j) he
    have hi : Twins (wordMatrix n P) i u := (hclass' i).trans
      (ei ▸ (hclass' u).symm)
    have hj : Twins (wordMatrix n P) j v := (hclass' j).trans
      (ej ▸ (hclass' v).symm)
    exact twinPair_forbidden hne hneq hi hj hf
  · obtain ⟨ei,ej⟩:=classCode_eq (cls:=cls) (i:=i) (j:=j) he
    have hi : Twins (wordMatrix n P) i v := (hclass' i).trans
      (ei ▸ (hclass' v).symm)
    have hj : Twins (wordMatrix n P) j u := (hclass' j).trans
      (ej ▸ (hclass' u).symm)
    exact twinPair_forbidden hne hneq.symm hi hj (cmp_swap_forbidden hneq hf)
theorem minPivotUnionCoverageCheck_topo {n P k : ℕ} {Z : PackedTopo} {pivot : ℕ}
    {words : List ℕ} {reps : List (Fin n×Fin n)} {cls : Fin n→Fin n} {cover : ℕ}
    (hn:0<n) (h:minPivotUnionCoverageCheck P k Z pivot words reps cls cover=true) :
    packedTopoCheck n P Z=true := by
  simp only [minPivotUnionCoverageCheck,Bool.and_eq_true] at h
  have hh:=h.1.1.1.1
  simp only [minPivotLeafCheck,dif_pos hn,Bool.and_eq_true] at hh
  exact hh.1.1

#print axioms minPivotUnionCoverageCheck_sound
end SelectionProjection.Certificate.WideGeneral
