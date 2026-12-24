import WordGroupMask
import GroupedFirstBlocks
namespace SelectionProjection.Certificate
/-- Validate a group mask against the semantic local refutation rule.
This avoids rerunning the cut/embedding validation for each covered
first comparison. -/
theorem wordGroupMask_sound_blocks {n m : ℕ} {P : Matrix n} {C : CutData n m}
    {Q : Matrix m} {k b c W Wrev S extra : ℕ}
    (hn : n≤16) (hcut : BlockProjectionValid P C k b c)
    (he : ∀ a d, rel (C.induced P) a d → rel Q a d)
    (hq : Hard Q (k-(maskSet n C.d).card) (b-c-1))
    (hs : ∀ i:Fin n, S.testBit i.val=true → ∃ j,C.keep i=some j)
    (hw : ∀ i j : Fin n, ∀ u v, C.keep i=some u → C.keep j=some v → 
      W.testBit (16*i.val+j.val)=Q u v ∧ Wrev.testBit (16*i.val+j.val)=Q v u)
    (hx : ∀ i j : Fin n, extra.testBit (16*i.val+j.val)=true → C.extraGuardB P i j=true)
    {i j : Fin n} (hne:i≠j)
    (h : (wordGroupMask W Wrev S extra).testBit (16*i.val+j.val)=true) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel P) k b := by
  let i' : Fin 16 := ⟨i.val,i.isLt.trans_le hn⟩
  let j' : Fin 16 := ⟨j.val,j.isLt.trans_le hn⟩
  have hh:=wordGroupMask_bit W Wrev S extra i' j'
  change (wordGroupMask W Wrev S extra).testBit (16*i.val+j.val)=
    (((W.testBit (16*i.val+j.val) || Wrev.testBit (16*i.val+j.val)) &&
      (S.testBit i.val && S.testBit j.val)) || extra.testBit (16*i.val+j.val)) at hh
  rw [hh] at h
  simp only [Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨hcmp,hi,hj⟩|hx'
  · obtain ⟨u,hu⟩:=hs i hi
    obtain ⟨v,hv⟩:=hs j hj
    apply grouped_retained_first_blocks hcut hu hv he hq
    obtain ⟨ha,hb⟩:=hw i j u v hu hv
    simpa [ha,hb] using hcmp
  · exact grouped_extra_first_blocks hcut hne he hq (hx i j hx')

#print axioms wordGroupMask_sound_blocks
end SelectionProjection.Certificate
