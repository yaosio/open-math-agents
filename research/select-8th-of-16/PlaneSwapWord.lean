import PlaneExtract
namespace SelectionProjection.Certificate.WideGeneral

/-- Groupwise bit swaps in plane layout can be checked without extracting
each record. The semantic bridge proves exactly the same per-record swap. -/
theorem planeWord_swap {W M width l n d:ℕ} (hl:l<width)
    (hB:planeWord M width l n<<<d<2^n)
    (hD:planeWord M width l n&&&(planeWord M width l n<<<d)=0) :
    planeWord (swapMasked W M (d*width)) width l n=
      swapMasked (planeWord W width l n) (planeWord M width l n) d := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i<n
  · have hm:(planeWord M width l n).testBit i=M.testBit (width*i+l):=by
      simp [planeWord_bit,hi]
    have hs:((planeWord M width l n)<<<d).testBit i=(M<<<(d*width)).testBit (width*i+l):=
      planeWord_shift_bit hl (by omega)
    have hd:¬((planeWord M width l n).testBit i=true ∧
        ((planeWord M width l n)<<<d).testBit i=true):=by
      rintro ⟨a,b⟩
      have h:=(and_eq_zero_iff_bits _ _).mp hD i a
      rw [b] at h
      contradiction
    have hg:¬(M.testBit (width*i+l)=true ∧ (M<<<(d*width)).testBit (width*i+l)=true):=by
      rwa [←hm,←hs]
    rw [planeWord_bit]
    simp only [hi,decide_true,Bool.true_and]
    rw [swapMasked_bit _ _ _ _ hg,swapMasked_bit _ _ _ _ hd,←hm,←hs]
    split
    · rename_i hm'
      have hh:i+d<n:=by
        by_contra! he
        have htrue:((planeWord M width l n)<<<d).testBit (i+d)=true:=by
          rw [Nat.testBit_shiftLeft]
          simp [hm',show i+d-d=i by omega,show d≤i+d by omega]
        have hf:=Nat.testBit_lt_two_pow (hB.trans_le (Nat.pow_le_pow_right (by decide) he))
        rw [htrue] at hf
        contradiction
      rw [show d*width+(width*i+l)=width*(d+i)+l by ring]
      simp [planeWord_bit,show d+i<n by omega]
    · split
      · rename_i hs'
        have hd':d≤i:=by
          simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hs'
          exact hs'.1
        have he:width*i+l-d*width=width*(i-d)+l:=by
          have hh:=Nat.mul_le_mul_left width hd'
          rw [Nat.mul_sub_left_distrib,Nat.mul_comm d width]
          omega
        rw [he]
        simp [planeWord_bit,show i-d<n by omega]
      · simp [planeWord_bit,hi]
  · rw [planeWord_bit]
    have hb:=swapMasked_bound (planeWord_bound W width l n) hB
    have hf:=Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n≤i)))
    simp [hi,hf]

theorem planeWord_rect {A B width l:ℕ} (hl:l<width) :
    planeWord (planeRect A B width) width l 256=
    rectWord (planeWord A width l 16) (planeWord B width l 16) := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht:t<256
  · let i:Fin 16:=⟨t/16,by omega⟩
    let j:Fin 16:=⟨t%16,by omega⟩
    have he:16*i.val+j.val=t:=by dsimp [i,j];omega
    rw [←he,planeWord_bit,rectWord_bit,planeRect_bit hl,planeWord_bit,planeWord_bit]
    have h0:i.val<16:=i.isLt
    have h1:j.val<16:=j.isLt
    simp [h0,h1,he,ht]
  · have hf:=Nat.testBit_lt_two_pow ((rectWord_bound (planeWord A width l 16) (planeWord B width l 16)).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 256≤t)))
    simp [planeWord_bit,ht,hf]

theorem planeWord_full {width l:ℕ} (hl:l<width) :
    planeWord (planeFull width 16) width l 16=65535 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [planeWord_bit,planeFull]
  have he:(65535:ℕ)=2^16-1:=by decide
  rw [he,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  by_cases hi:i<16
  · have hh:width*i+l<width*16:=by
      have h:=Nat.mul_le_mul_left width (show i+1≤16 by omega)
      rw [Nat.mul_succ] at h
      omega
    simp [hi,hh,Nat.mul_comm]
  · simp [hi]

#print axioms planeWord_swap
#print axioms planeWord_rect
end SelectionProjection.Certificate.WideGeneral
