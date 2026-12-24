import PackedLeafTwinMM
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

def representativeCoverageCheck {n : ℕ} (P : Matrix n) (cls : Fin n→Fin n)
    (cover : ℕ) : Bool :=
  allFin n (fun i=>cls (cls i)==cls i) &&
  allFin n (fun i=>i==cls i || cover.testBit (classCode cls i i)) &&
  let reps:=(List.finRange n).filter fun i=>cls i==i
  reps.all (fun i=>reps.all fun j=>
    if i==j || P i j || P j i then true else cover.testBit (classCode cls i j))

theorem representativeCoverageCheck_sound {n : ℕ} {P : Matrix n} {cls : Fin n→Fin n}
    {cover : ℕ} (htwins:∀ i,Twins P i (cls i))
    (h:representativeCoverageCheck P cls cover=true) :
    ∀ i j:Fin n,(if i==j || P i j || P j i then true else cover.testBit (classCode cls i j))=true := by
  simp only [representativeCoverageCheck,Bool.and_eq_true,allFin_iff,beq_iff_eq,
    Bool.or_eq_true,List.all_eq_true,List.mem_filter,List.mem_finRange,true_and] at h
  obtain ⟨⟨hfix,hdiag⟩,hrep⟩:=h
  intro i j
  by_cases he:i=j
  · simp [he]
  · cases hp:P i j with
    | true=>simp [hp]
    | false=>
      cases hq:P j i with
      | true=>simp [hq]
      | false=>
        by_cases hc:cls i=cls j
        · rcases hdiag i with hi|hi
          · have hj:j≠cls j:=by
              intro hh
              exact he (hi.trans (hc.trans hh.symm))
            have hh:=(hdiag j).resolve_left hj
            simpa [he,classCode,hc] using hh
          · simpa [he,classCode,hc] using hi
        · have hp':P (cls i) (cls j)=false := by
            rw [←(htwins i).1 (cls j),←(htwins j).2 i]
            exact hp
          have hq':P (cls j) (cls i)=false := by
            rw [←(htwins j).1 (cls i),←(htwins i).2 j]
            exact hq
          have hh:=hrep (cls i) (hfix i) (cls j) (hfix j)
          simp only [hc,beq_false_of_ne,hp',hq',Bool.false_or,if_false] at hh
          simpa [he,classCode,hfix] using hh

def repPackedUnionCoverageCheck {n : ℕ} (P k : ℕ)
    (words : List ℕ) (reps : List (Fin n×Fin n)) (cls : Fin n→Fin n) (cover : ℕ) : Bool :=
  let W:=unionGroupMasks words
  packedLeafNoCheck n P k &&
  allFin n (fun i=>packedTwinCheck P i (cls i)) &&
  reps.all (fun (i,j)=>decide (i≠j) &&
    (W.testBit (16*i.val+j.val) || W.testBit (16*j.val+i.val))) &&
  decide (coverageMask cls reps=cover) &&
  representativeCoverageCheck (wordMatrix n P) cls cover

theorem repPackedUnionCoverageCheck_sound {n P k b : ℕ}
    {words : List ℕ} {reps : List (Fin n×Fin n)} {cls : Fin n→Fin n} {cover : ℕ}
    (h16:n≤16)
    (hw : ∀ w∈words, ∀ i j:Fin n,i≠j → w.testBit (16*i.val+j.val)=true →
      ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k (b+1))
    (h:repPackedUnionCoverageCheck P k words reps cls cover=true) :
    Hard (wordMatrix n P) k (b+1) := by
  apply packedUnionCoverageCheck_sound h16 hw
  simp only [repPackedUnionCoverageCheck,packedUnionCoverageCheck,Bool.and_eq_true,allFin_iff] at *
  obtain ⟨⟨⟨⟨hl,hc⟩,hr⟩,hv⟩,hm⟩:=h
  exact ⟨⟨⟨⟨hl,hc⟩,hr⟩,hv⟩,
    representativeCoverageCheck_sound (fun i=>twinsB_sound (packedTwinCheck_sound h16 (hc i))) hm⟩

#print axioms repPackedUnionCoverageCheck_sound
end SelectionProjection.Certificate.WideGeneral
