import PlaneSegmentUnion
import PlaneDirectCoverage
namespace SelectionProjection.Certificate.WideGeneral

def planeSegCovered (IDs C required width s:ℕ):Bool :=
  decide (required&&&planeSegmentUnion IDs (C|||planeTranspose C width) width s=required)

/-- Variable-length parent segments are validated in parallel. Any
representative bit covered at a parent lane has a genuine refuting
group with exactly that parent's ID; no padding is required. -/
theorem compactSegmentParentStep {T:CompactClaimTable} {parent:ℕ→ℕ}
    {id IDs C required width l s:ℕ}
    (hl:l<width) (hn:(T.claim id).n≤16) (hb:0<(T.claim id).b)
    (hid:parent l=id)
    (hID:∀ j,j<width→planeWord IDs width j 32=parent j)
    (hcover:planeSegCovered IDs C required width s=true)
    (hGroup:∀ a,a<width→∀ i j:Fin (T.claim (parent a)).n,i≠j→
      (planeWord C width a 256).testBit (16*i.val+j.val)=true→
      ∃ ref,ref<parent a ∧ ((T.claim ref).Sound→∀ x y:Tree (T.claim (parent a)).n,
        ¬selectsWithin (.cmp i j x y) (rel (wordMatrix (T.claim (parent a)).n
          (T.claim (parent a)).word)) (T.claim (parent a)).k (T.claim (parent a)).b))
    (hRep:∀ i j:Fin (T.claim id).n,i≠j→
      ¬rel (wordMatrix (T.claim id).n (T.claim id).word) i j→
      ¬rel (wordMatrix (T.claim id).n (T.claim id).word) j i→
      ∃ x y:Fin (T.claim id).n,x≠y ∧
        Twins (wordMatrix (T.claim id).n (T.claim id).word) i x ∧
        Twins (wordMatrix (T.claim id).n (T.claim id).word) j y ∧
        (planeWord required width l 256).testBit (16*x.val+y.val)=true)
    (hOne:∃ i j:Fin (T.claim id).n,i≠j ∧
      (planeWord required width l 256).testBit (16*i.val+j.val)=true)
    (hEarlier:∀ j,j<id→(T.claim j).Sound):(T.claim id).Sound := by
  have hf (i j:Fin (T.claim id).n) (hne:i≠j)
      (hr:(planeWord required width l 256).testBit (16*i.val+j.val)=true):
      ∀ a t:Tree (T.claim id).n,¬selectsWithin (.cmp i j a t)
        (rel (wordMatrix (T.claim id).n (T.claim id).word)) (T.claim id).k (T.claim id).b := by
    simp only [planeSegCovered,decide_eq_true_eq] at hcover
    have he:=congrArg (fun v:ℕ=>planeWord v width l 256) hcover
    rw [planeWord_and] at he
    have hbit:=(and_eq_left_iff_bits _ _).mp he _ hr
    have hp:16*i.val+j.val<256:=by have:=i.isLt;have:=j.isLt;omega
    obtain ⟨a,ha,hEq,hbit⟩:=planeSegmentUnion_sound hl hp hbit
    rw [hID a ha,hID l hl,hid] at hEq
    have hg:=hGroup a ha
    rw [hEq] at hg
    rw [planeWord_or,planeTranspose_extract ha,Nat.testBit_or,Bool.or_eq_true] at hbit
    rcases hbit with h|h
    · obtain ⟨r,hr,hproof⟩:=hg i j hne h
      exact hproof (hEarlier r hr)
    · let x:Fin 16:=⟨i.val,i.isLt.trans_le hn⟩
      let y:Fin 16:=⟨j.val,j.isLt.trans_le hn⟩
      have ht:=transposeWord16_bit (planeWord C width a 256) x y
      change (transposeWord16 (planeWord C width a 256)).testBit (16*i.val+j.val)=
        (planeWord C width a 256).testBit (16*j.val+i.val) at ht
      rw [ht] at h
      obtain ⟨r,hr,hproof⟩:=hg j i hne.symm h
      exact cmp_swap_forbidden hne.symm (hproof (hEarlier r hr))
  obtain ⟨i,j,hne,hr⟩:=hOne
  apply hard_of_covered_comparisons hb ⟨i,j,hf i j hne hr⟩
  intro i j hne hij hji
  obtain ⟨x,y,hxy,hit,hjt,hcov⟩:=hRep i j hne hij hji
  exact twinPair_forbidden hne hxy hit hjt (hf x y hxy hcov)

/-- The finite table is sound by one induction, even with variable
length groups and analytic/projection base steps. -/
theorem compactClaimTable_sound {T:CompactClaimTable}
    (h:∀ i,i<T.count→(∀ j,j<i→(T.claim j).Sound)→(T.claim i).Sound):
    ∀ i,i<T.count→(T.claim i).Sound := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih=>
    intro hi
    exact h i hi (fun j hj=>ih j hj (hj.trans hi))

#print axioms compactSegmentParentStep
#print axioms compactClaimTable_sound
end SelectionProjection.Certificate.WideGeneral
