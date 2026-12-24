import WordGroupMask
import MaskCoverageFirst
namespace SelectionProjection.Certificate

def wordUnionCoverageCheck {n : ℕ} (P : Matrix n) (k : ℕ)
    (words : List ℕ) (reps : List (Fin n × Fin n))
    (cls : Fin n→Fin n) (cover : ℕ) : Bool :=
  let W:=unionGroupMasks words
  leafNoCheck P k &&
  allFin n (fun i=>twinsB P i (cls i)) &&
  reps.all (fun (i,j)=>decide (i≠j) &&
    (W.testBit (16*i.val+j.val) || W.testBit (16*j.val+i.val))) &&
  decide (coverageMask cls reps=cover) &&
  allFin n (fun i=>allFin n (fun j=>
    if i==j || P i j || P j i then true
    else cover.testBit (classCode cls i j)))

theorem wordUnionCoverageCheck_sound {n : ℕ} {P : Matrix n} {k b : ℕ}
    {words : List ℕ} {reps : List (Fin n × Fin n)} {cls : Fin n→Fin n} {cover : ℕ}
    (hw : ∀ w∈words, ∀ i j : Fin n, i≠j → w.testBit (16*i.val+j.val)=true →
      ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel P) k (b+1))
    (h : wordUnionCoverageCheck P k words reps cls cover=true) :
    Hard P k (b+1) := by
  simp only [wordUnionCoverageCheck,Bool.and_eq_true,List.all_eq_true,
    allFin_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl,hclass⟩,hr⟩,hcover⟩,hm⟩ := h
  apply noSelection_of_forbidden_first (rel P) k b (leafNoCheck_sound hl)
  intro i j hne hij hji
  have h0 : P i j=false := by cases he:P i j <;> simp_all [rel]
  have h1 : P j i=false := by cases he:P j i <;> simp_all [rel]
  have hh:=hm i j
  simp [hne,h0,h1] at hh
  rw [←hcover] at hh
  obtain ⟨⟨u,v⟩,hmem,he⟩ := coverageMask_has (cls:=cls) (i:=i) (j:=j) (xs:=reps) hh
  have hpair:=hr (u,v) hmem
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at hpair
  obtain ⟨hneq,hbits⟩:=hpair
  have hf : ∀ a t : Tree n, ¬ selectsWithin (.cmp u v a t) (rel P) k (b+1) := by
    rcases hbits with hbits|hbits
    · obtain ⟨w,hmem',hbit⟩:=unionGroupMasks_has hbits
      exact hw w hmem' u v hneq hbit
    · obtain ⟨w,hmem',hbit⟩:=unionGroupMasks_has hbits
      exact cmp_swap_forbidden hneq.symm (hw w hmem' v u hneq.symm hbit)
  rcases he with he|he
  · obtain ⟨ei,ej⟩:=classCode_eq (cls:=cls) (i:=i) (j:=j) he
    have hi : Twins P i u := (twinsB_sound (hclass i)).trans
      (ei ▸ (twinsB_sound (hclass u)).symm)
    have hj : Twins P j v := (twinsB_sound (hclass j)).trans
      (ej ▸ (twinsB_sound (hclass v)).symm)
    exact twinPair_forbidden hne hneq hi hj hf
  · obtain ⟨ei,ej⟩:=classCode_eq (cls:=cls) (i:=i) (j:=j) he
    have hi : Twins P i v := (twinsB_sound (hclass i)).trans
      (ei ▸ (twinsB_sound (hclass v)).symm)
    have hj : Twins P j u := (twinsB_sound (hclass j)).trans
      (ej ▸ (twinsB_sound (hclass u)).symm)
    exact twinPair_forbidden hne hneq.symm hi hj (cmp_swap_forbidden hneq hf)
#print axioms wordUnionCoverageCheck_sound
end SelectionProjection.Certificate
