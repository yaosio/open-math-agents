import StrictPlaneCheck
import PlaneBlockOr
namespace SelectionProjection.Certificate.WideGeneral

/-- Match equal 32-bit parent IDs at a known lane displacement. The
low mask prevents shift across the end of a plane. No sortedness
assumption is required for soundness. -/
def planeSameOffset (IDs width d:ℕ):ℕ :=
  let diff:=IDs^^^(IDs>>>d)
  let bad:=spreadOr width 5 diff
  (2^(width-d)-1)&&&(planeFullMask width^^^bad)

theorem planeSameOffset_sound {IDs width d l:ℕ}
    (hl:l<width) (h:(planeSameOffset IDs width d).testBit l=true):
    l+d<width ∧ planeWord IDs width l 32=planeWord IDs width (l+d) 32 := by
  simp only [planeSameOffset,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq] at h
  have hld:l+d<width:=by omega
  have hfull:(planeFullMask width).testBit l=true:=by
    simp [planeFullMask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hl]
  rw [hfull] at h
  have hbad:(spreadOr width 5 (IDs^^^(IDs>>>d))).testBit l=false:=by
    cases e:(spreadOr width 5 (IDs^^^(IDs>>>d))).testBit l <;> simp_all
  refine ⟨hld,?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i<32
  · have hdiff:(IDs^^^(IDs>>>d)).testBit (width*i+l)=false:=by
      cases e:(IDs^^^(IDs>>>d)).testBit (width*i+l)
      · rfl
      · have hh:(spreadOr width 5 (IDs^^^(IDs>>>d))).testBit l=true:=
          (spreadOr_bit _ _ _ _).mpr ⟨i,hi,by simpa [Nat.mul_comm,Nat.add_comm] using e⟩
        rw [hbad] at hh
        contradiction
    rw [Nat.testBit_xor,Nat.testBit_shiftRight] at hdiff
    simp only [planeWord_bit,hi,decide_true,Bool.true_and]
    rw [show width*i+(l+d)=d+(width*i+l) by omega]
    cases a:IDs.testBit (width*i+l) <;> cases b:IDs.testBit (d+(width*i+l)) <;> simp [a,b] at hdiff ⊢
  · simp [planeWord_bit,hi]

/-- Segmented forward OR of comparison words: at doubling stage s,
only propagate bits from another lane carrying the same parent ID.
This avoids rounding each parent group to a power-of-two block. -/
def planeSegmentUnion (IDs C width:ℕ):ℕ→ℕ
  | 0=>C
  | s+1=>
    let A:=planeSegmentUnion IDs C width s
    let d:=2^s
    strictNat A fun a=>
      a|||((a>>>d)&&&repeatWord (planeSameOffset IDs width d) width 8)

theorem planeSameOffset_bound (IDs width d:ℕ):planeSameOffset IDs width d<2^width := by
  unfold planeSameOffset
  dsimp only
  have h:2^(width-d)≤2^width:=Nat.pow_le_pow_right (by decide) (by omega)
  have hp:=Nat.two_pow_pos (width-d)
  have h0:2^(width-d)-1<2^width:=by omega
  exact Nat.and_le_left.trans_lt h0

theorem planeSegmentUnion_sound {IDs C width l s p:ℕ}
    (hl:l<width) (hp:p<256)
    (h:(planeWord (planeSegmentUnion IDs C width s) width l 256).testBit p=true):
    ∃ j,j<width ∧ planeWord IDs width j 32=planeWord IDs width l 32 ∧
      (planeWord C width j 256).testBit p=true := by
  induction s generalizing l with
  | zero=>exact ⟨l,hl,rfl,h⟩
  | succ s ih=>
    simp only [planeSegmentUnion,strictNat_eq,planeWord_bit,hp,decide_true,Bool.true_and,
      Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨h,hm⟩
    · exact ih hl (by simpa [planeWord_bit,hp] using h)
    · rw [repeatWord_bit (planeSameOffset_bound IDs width (2^s))] at hm
      have hmod:(width*p+l)%width=l:=by rw [Nat.add_mod,Nat.mul_mod];simp [Nat.mod_eq_of_lt hl]
      simp only [hmod,Bool.and_eq_true] at hm
      have ⟨hld,he⟩:=planeSameOffset_sound hl hm.2
      have hh:(planeWord (planeSegmentUnion IDs C width s) width (l+2^s) 256).testBit p=true:=by
        simpa [planeWord_bit,hp,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
      obtain ⟨j,hj,hid,hc⟩:=ih hld hh
      exact ⟨j,hj,hid.trans he.symm,hc⟩

#print axioms planeSameOffset_sound
#print axioms planeSegmentUnion_sound
end SelectionProjection.Certificate.WideGeneral
