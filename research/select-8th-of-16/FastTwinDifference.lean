import FastRectOps
namespace SelectionProjection.Certificate.WideGeneral

/-- A row/column disagreement is XOR, not two rectangles and an OR.
The entire 16-by-16 collection is still computed in one packed word. -/
def planeDiffMaskXor (A width:ℕ) (tr:BitRoute):ℕ :=
  strictNat (A&&&planeFull width 16) fun a=>
  strictNat (repeatWord (cachedBitRoute a tr) width 4) fun r=>
  (r^^^repeatWord a (16*width) 4)&&&planeFull width 256

theorem planeDiffMaskXor_bit {A width l:ℕ} {tr:BitRoute}
    (hl:l<width) (i j:Fin 16)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    (planeDiffMaskXor A width tr).testBit (width*(16*i.val+j.val)+l)=
      (A.testBit (width*i.val+l)^^A.testBit (width*j.val+l)) := by
  have hi:width*i.val+l<width*16:=by
    have h:=Nat.mul_le_mul_left width (show i.val+1≤16 from i.isLt);rw [Nat.mul_succ] at h;omega
  have hj:width*j.val+l<width*16:=by
    have h:=Nat.mul_le_mul_left width (show j.val+1≤16 from j.isLt);rw [Nat.mul_succ] at h;omega
  have hab:width*(16*i.val+j.val)+l<width*256:=by
    have h:=Nat.mul_le_mul_left width (show 16*i.val+j.val+1≤256 by have:=i.isLt;have:=j.isLt;omega)
    rw [Nat.mul_succ] at h;omega
  have hf:(planeFull width 16).testBit (width*j.val+l)=true:=by simp [planeFull,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hj]
  have hb:(planeFull width 16&&&planeFull width 16)<2^(16*width):=by
    rw [Nat.and_self,Nat.mul_comm];simp [planeFull,Nat.shiftLeft_eq,Nat.two_pow_pos]
  have ha:(A&&&planeFull width 16)<2^(16*width):=by
    rw [Nat.mul_comm];exact Nat.and_lt_two_pow _ (by simp [planeFull,Nat.shiftLeft_eq])
  have hmod:(width*(16*i.val+j.val)+l)%(16*width)=width*j.val+l:=by
    rw [show width*(16*i.val+j.val)+l=(16*width)*i.val+(width*j.val+l) by ring,Nat.add_mod]
    have hj':width*j.val+l<16*width:=by simpa [Nat.mul_comm] using hj
    simp [Nat.mod_eq_of_lt hj']
  have hlt:width*(16*i.val+j.val)+l<16*width*2^4:=by
    rw [show 16*width*2^4=width*256 by ring];exact hab
  have hr:=planeRectFast_bit (A:=A) (B:=planeFull width 16) hl i j ht
  simp only [planeRectFast,strictNat_eq,Nat.testBit_and,hf,Bool.and_true] at hr
  rw [repeatWord_bit hb,hmod] at hr
  simp only [hlt,decide_true,Bool.true_and,Nat.testBit_and,hf,Bool.and_true] at hr
  simp only [planeDiffMaskXor,strictNat_eq,Nat.testBit_and,Nat.testBit_xor,hr]
  rw [repeatWord_bit ha,hmod]
  have hlt':width*(16*i.val+j.val)+l<16*width*16:=hlt
  simp [hlt',planeFull,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hj,hab]

theorem planeDiffMaskXor_eq (A width:ℕ) (tr:BitRoute)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    planeDiffMaskXor A width tr=planeDiffMask A width := by
  have hf:planeDiffMaskXor A width tr<2^(width*256):=by
    simp only [planeDiffMaskXor,strictNat_eq]
    exact Nat.and_lt_two_pow _ (by simp [planeFull,Nat.shiftLeft_eq])
  have hbound (A B:ℕ):planeRect A B width<2^(width*256):=by
    unfold planeRect
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
      packLaneList_bound' (16*width) ((List.range 16).map fun i=>repeatWord (laneSlice A width i) width 4&&&B)
  have hs:planeDiffMask A width<2^(width*256):=by
    simp only [planeDiffMask]
    exact Nat.or_lt_two_pow (hbound _ _) (hbound _ _)
  apply Nat.eq_of_testBit_eq
  intro idx
  by_cases h:idx<width*256
  · have hp:0<width:=by omega
    let l:=idx%width
    let q:=idx/width
    have hl:l<width:=Nat.mod_lt _ hp
    have hq:q<256:=by dsimp [q];rw [Nat.div_lt_iff_lt_mul hp];simpa [Nat.mul_comm] using h
    let i:Fin 16:=⟨q/16,by omega⟩
    let j:Fin 16:=⟨q%16,by omega⟩
    have he:16*i.val+j.val=q:=by dsimp [i,j];omega
    have hi:idx=width*q+l:=by dsimp [q,l];exact (Nat.div_add_mod idx width).symm
    rw [hi,←he,planeDiffMaskXor_bit hl i j ht,planeDiffMask_bit hl]
  · rw [Nat.testBit_lt_two_pow (hf.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))),
      Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))]

#print axioms planeDiffMaskXor_eq
end SelectionProjection.Certificate.WideGeneral
