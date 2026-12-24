import CachedTransposeMasks
namespace SelectionProjection.Certificate.WideGeneral

/-- Repeat a column-sparse matrix across the sixteen columns, then
intersect with the repeated row mask. -/
def planeRectFast (A B width:ℕ) (tr:BitRoute):ℕ :=
  strictNat (cachedBitRoute (A&&&planeFull width 16) tr) fun col=>
  strictNat (repeatWord col width 4) fun rows=>
  rows&&&repeatWord (B&&&planeFull width 16) (16*width) 4

theorem repeatUnbounded_bit (A width k idx:ℕ):
    (repeatWord A width k).testBit idx=true ↔
      ∃ j<2^k, width*j≤idx ∧ A.testBit (idx-width*j)=true := by
  induction k generalizing idx with
  | zero=>simp [repeatWord]
  | succ k ih=>
    simp only [repeatWord,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,ih]
    constructor
    · rintro (⟨j,hj,hle,hb⟩|⟨hle,⟨j,hj,hjle,hb⟩⟩)
      · exact ⟨j,by rw [Nat.pow_succ,Nat.mul_two];omega,hle,hb⟩
      · refine ⟨2^k+j,by rw [Nat.pow_succ,Nat.mul_two];omega,?_,?_⟩
        · rw [Nat.mul_add];omega
        · rw [Nat.mul_add];convert hb using 2 <;> omega
    · rintro ⟨j,hj,hle,hb⟩
      by_cases h:j<2^k
      · exact Or.inl ⟨j,h,hle,hb⟩
      · right
        have hj':j=2^k+(j-2^k):=by omega
        rw [hj',Nat.mul_add] at hle hb
        refine ⟨by omega,⟨j-2^k,by rw [Nat.pow_succ,Nat.mul_two] at hj;omega,by omega,?_⟩⟩
        convert hb using 2 <;> omega

theorem planeTranspose_bit_at {W width l:ℕ} (hl:l<width) (i j:Fin 16):
    (planeTranspose W width).testBit (width*(16*i.val+j.val)+l)=
      W.testBit (width*(16*j.val+i.val)+l) := by
  have hh:=congrArg (fun v:ℕ=>v.testBit (16*i.val+j.val)) (planeTranspose_extract (W:=W) hl)
  have ht:=transposeWord16_bit (planeWord W width l 256) i j
  change (transposeWord16 (planeWord W width l 256)).testBit (16*i.val+j.val)=
    (planeWord W width l 256).testBit (16*j.val+i.val) at ht
  rw [ht] at hh
  have h1:16*i.val+j.val<256:=by have:=i.isLt;have:=j.isLt;omega
  have h2:16*j.val+i.val<256:=by have:=i.isLt;have:=j.isLt;omega
  simpa [planeWord_bit,h1,h2] using hh

theorem planeRectFast_bit {A B width l:ℕ} {tr:BitRoute} (hl:l<width) (i j:Fin 16)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    (planeRectFast A B width tr).testBit (width*(16*i.val+j.val)+l)=
      (A.testBit (width*i.val+l)&&B.testBit (width*j.val+l)) := by
  simp only [planeRectFast,strictNat_eq,cachedTranspose_eq _ _ _ ht,Nat.testBit_and]
  have hb:(B&&&planeFull width 16)<2^(16*width):=by
    rw [Nat.mul_comm];exact Nat.and_lt_two_pow _ (by simp [planeFull,Nat.shiftLeft_eq,Nat.two_pow_pos])
  rw [repeatWord_bit hb]
  have hlt:width*(16*i.val+j.val)+l<16*width*2^4:=by
    have hh:16*i.val+j.val+1≤256:=by have:=i.isLt;have:=j.isLt;omega
    have h:=Nat.mul_le_mul_left width hh
    rw [Nat.mul_succ] at h
    rw [show 16*width*2^4=width*256 by ring];omega
  have hmod:(width*(16*i.val+j.val)+l)%(16*width)=width*j.val+l:=by
    rw [show width*(16*i.val+j.val)+l=(16*width)*i.val+(width*j.val+l) by ring,Nat.add_mod]
    have hj:width*j.val+l<16*width:=by
      have h:=Nat.mul_le_mul_left width (show j.val+1≤16 by exact j.isLt)
      rw [Nat.mul_succ,Nat.mul_comm width 16] at h;omega
    simp [Nat.mod_eq_of_lt hj]
  -- Left repetition reaches the unique column-zero bit in the same row.
  have hleft:(repeatWord (planeTranspose (A&&&planeFull width 16) width) width 4).testBit
      (width*(16*i.val+j.val)+l)=A.testBit (width*i.val+l):=by
    apply Bool.eq_iff_iff.mpr
    rw [repeatUnbounded_bit]
    constructor
    · rintro ⟨v,hv,hvle,hvbit⟩
      have hrow:v≤16*i.val+j.val:=by
        by_contra! h
        have hp:=Nat.mul_le_mul_left width h
        rw [Nat.mul_succ] at hp
        omega
      let q:=16*i.val+j.val-v
      have hq:q<256:=by dsimp [q];have:=i.isLt;have:=j.isLt;omega
      let a:Fin 16:=⟨q/16,by omega⟩
      let b:Fin 16:=⟨q%16,by omega⟩
      have he:16*a.val+b.val=q:=by dsimp [a,b];omega
      have hidx:width*(16*i.val+j.val)+l-width*v=width*q+l:=by
        dsimp [q];rw [Nat.mul_sub_left_distrib]
        have hp:=Nat.mul_le_mul_left width hrow;omega
      rw [hidx,←he,planeTranspose_bit_at hl a b,Nat.testBit_and,Bool.and_eq_true] at hvbit
      have hx:=hvbit.2
      simp only [planeFull,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hx
      have hba:16*b.val+a.val<16:=by
        by_contra! hn
        have h:=Nat.mul_le_mul_left width hn
        omega
      have hb0:b.val=0:=by omega
      have hvj:v=j.val:=by dsimp [q,a,b] at he hb0;omega
      have hai:a.val=i.val:=by dsimp [a,q];rw [hvj];simp
      simpa [hb0,hai] using hvbit.1
    · intro h
      refine ⟨j.val,j.isLt,?_,?_⟩
      · rw [Nat.mul_add];omega
      · have hidx:width*(16*i.val+j.val)+l-width*j.val=width*(16*i.val+0)+l:=by rw [Nat.mul_add,Nat.add_zero];omega
        rw [hidx]
        change (planeTranspose (A&&&planeFull width 16) width).testBit (width*(16*i.val+(0:Fin 16).val)+l)=true
        rw [planeTranspose_bit_at hl i (0:Fin 16),Nat.testBit_and,Bool.and_eq_true]
        refine ⟨by simpa using h,?_⟩
        simp only [planeFull,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
        have hm:=Nat.mul_le_mul_left width (show i.val+1≤16 from i.isLt)
        rw [Nat.mul_succ] at hm
        simpa using (show width*i.val+l<width*16 by omega)
  rw [hleft,hmod,Nat.testBit_and]
  have hj:width*j.val+l<width*16:=by
    have hm:=Nat.mul_le_mul_left width (show j.val+1≤16 from j.isLt)
    rw [Nat.mul_succ] at hm;omega
  have hlt':width*(16*i.val+j.val)+l<16*width*16:=hlt
  simp [hlt',planeFull,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hj]
#print axioms planeRectFast_bit

theorem planeRectFast_eq (A B width:ℕ) (tr:BitRoute)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    planeRectFast A B width tr=planeRect A B width := by
  have hf:planeRectFast A B width tr<2^(width*256):=by
    simp only [planeRectFast,strictNat_eq]
    have hb:(B&&&planeFull width 16)<2^(16*width):=by
      rw [Nat.mul_comm];exact Nat.and_lt_two_pow _ (by simp [planeFull,Nat.shiftLeft_eq])
    have h:=repeatWord_bound' hb 4
    rw [show 16*width*2^4=width*256 by ring] at h
    exact Nat.and_lt_two_pow _ h
  have hs:planeRect A B width<2^(width*256):=by
    unfold planeRect
    have h:=packLaneList_bound' (16*width) ((List.range 16).map fun i=>repeatWord (laneSlice A width i) width 4&&&B)
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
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
    rw [hi,←he,planeRectFast_bit hl i j ht,planeRect_bit hl]
  · have hf':=(Nat.testBit_lt_two_pow (hf.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))))
    have hs':=(Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))))
    rw [hf',hs']

#print axioms planeRectFast_eq
end SelectionProjection.Certificate.WideGeneral
