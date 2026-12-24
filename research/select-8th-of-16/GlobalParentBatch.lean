import PlaneParentCoverageCheck
namespace SelectionProjection.Certificate.WideGeneral

/-- One independent parent-coverage check for a batch. Only the start
lanes of complete parent segments are selected. The coverage mask is
computed from the group data, not separately supplied. -/
def compactParentBatchCheck (PC C E Start width s:ℕ):Bool :=
  strictNat PC fun pc=>
  strictNat C fun c=>
  strictNat (planeUpperDecode pc width) fun p=>
  strictNat (planeField pc width 120 5) fun n=>
  strictNat (planeField pc width 130 5) fun b=>
  strictNat (planeSegmentUnion (pc>>>(width*144)) (c|||planeTranspose c width) width s) fun u=>
    decide (Start<2^width) &&
    planeLessAllCheck n (planeConst width 5 17) width 5 Start &&
    planeLessAllCheck 0 b width 5 Start &&
    planeParentCoverageCheck p (planeRange16 n width) E u Start width

theorem compactParentBatch_sound {T:CompactClaimTable} {parent:ℕ→ℕ}
    {PC C E Start width s l:ℕ}
    (hl:l<width) (hs:Start.testBit l=true)
    (hRec:∀ a,a<width→planeWord PC width a 256=T.record (parent a))
    (hBound:∀ a,a<width→parent a<2^32)
    (hGroup:∀ a,a<width→∀ i j:Fin (T.claim (parent a)).n,i≠j→
      (planeWord C width a 256).testBit (16*i.val+j.val)=true→
      ∃ ref,ref<parent a ∧ ((T.claim ref).Sound→∀ x y:Tree (T.claim (parent a)).n,
        ¬selectsWithin (.cmp i j x y) (rel (wordMatrix (T.claim (parent a)).n
          (T.claim (parent a)).word)) (T.claim (parent a)).k (T.claim (parent a)).b))
    (h:compactParentBatchCheck PC C E Start width s=true)
    (hEarlier:∀ j,j<parent l→(T.claim j).Sound):
      (T.claim (parent l)).Sound := by
  simp only [compactParentBatchCheck,strictNat_eq,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨hS,hN,hB,hCoverage⟩:=h
  have hPN:=compactField_n hl (hRec l hl)
  have hPB:=compactField_b hl (hRec l hl)
  have hP:=compactField_word hl (hRec l hl)
  have hN':=(planeLessAllCheck_sound hl hs hN)
  rw [hPN,planeConst_extract hl (by decide:17<2^5)] at hN'
  have hn:(T.claim (parent l)).n≤16:=by omega
  have hB':=planeLessAllCheck_sound hl hs hB
  rw [planeWord_zero,hPB] at hB'
  let IDs:=PC>>>(width*144)
  let U:=planeSegmentUnion IDs (C|||planeTranspose C width) width s
  have hF:planeWord (planeRange16 (planeField PC width 120 5) width) width l 16=
      2^(T.claim (parent l)).n-1 := by
    rw [planeRange16_extract hl (by rw [hPN];exact hn),hPN]
  have hID (a:ℕ) (ha:a<width):planeWord IDs width a 32=parent a:=
    compactField_id (hRec a ha) (hBound a ha)
  have hCov:planeSegCovered IDs C U width s=true:=by
    simp [planeSegCovered,U,Nat.and_self]
  refine compactSegmentParentStep hl hn hB' rfl hID hCov hGroup ?_ ?_ hEarlier
  · intro i j hne hij hji
    have hh:=planeParentCoverageCheck_rep hl hn hF hS hs hCoverage i j hne
      (by simpa only [hP] using hij) (by simpa only [hP] using hji)
    simpa only [hP] using hh
  · exact planeParentCoverageCheck_one hl hn hF hS hs hCoverage

/-- Combining both phases with strict normalization of the gathered
tables prevents evaluating the large global table twice. -/
def compactStrictFullBatchCheck (PC QC D U S C R J E Start width s:ℕ) (rs:Route):Bool :=
  strictNat PC fun pc=>
  strictNat QC fun qc=>
    compactStrictCheck pc qc D U S C R J width rs &&
    compactParentBatchCheck pc C E Start width s

theorem compactStrictFullBatchCheck_sound {PC QC D U S C R J E Start width s:ℕ} {rs:Route}
    (h:compactStrictFullBatchCheck PC QC D U S C R J E Start width s rs=true):
    compactStrictCheck PC QC D U S C R J width rs=true ∧
    compactParentBatchCheck PC C E Start width s=true := by
  simpa only [compactStrictFullBatchCheck,strictNat_eq,Bool.and_eq_true] using h

#print axioms compactParentBatch_sound
#print axioms compactStrictFullBatchCheck_sound
end SelectionProjection.Certificate.WideGeneral
