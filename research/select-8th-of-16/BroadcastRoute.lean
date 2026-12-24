import FastRectOps
namespace SelectionProjection.Certificate.WideGeneral

def planeColBroadcast (S width : ℕ) : ℕ :=
  repeatWord (S &&& planeFull width 16) (16*width) 4

theorem planeColBroadcast_eq (S width : ℕ) :
    planeColBroadcast S width=planeRect (planeFull width 16) S width := by
  have hb:(S&&&planeFull width 16)<2^(16*width):=by
    rw [Nat.mul_comm];exact Nat.and_lt_two_pow _ (by simp [planeFull,Nat.shiftLeft_eq])
  have hf:planeColBroadcast S width<2^(width*256):=by
    unfold planeColBroadcast
    have h:=repeatWord_bound' hb 4
    rw [show 16*width*2^4=width*256 by ring] at h
    exact h
  have hs:planeRect (planeFull width 16) S width<2^(width*256):=by
    unfold planeRect
    have h:=packLaneList_bound' (16*width) ((List.range 16).map fun i=>repeatWord (laneSlice (planeFull width 16) width i) width 4&&&S)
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
    have hi':width*i.val+l<width*16:=by
      have h1:width*(i.val+1)≤width*16:=Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at h1
      omega
    have hj':width*j.val+l<width*16:=by
      have h1:width*(j.val+1)≤width*16:=Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at h1
      omega
    have hmod:(width*(16*i.val+j.val)+l)%(16*width)=width*j.val+l:=by
      rw [show width*(16*i.val+j.val)+l=(16*width)*i.val+(width*j.val+l) by ring,Nat.add_mod]
      simp [Nat.mod_eq_of_lt (by omega : width*j.val+l<16*width)]
    have hlim:width*(16*i.val+j.val)+l<16*width*2^4:=by
      rw [he,←hi]
      simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
    rw [hi,←he,planeRect_bit hl,planeColBroadcast,repeatWord_bit hb,hmod]
    have hlim2:width*(16*i.val+j.val)+l < 16*(width*16) := by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hlim
    simp [planeFull,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi',hj',hlim2,Nat.mul_comm]
  · have hf':=(Nat.testBit_lt_two_pow (hf.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))))
    have hs':=(Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))))
    rw [hf',hs']

def planeVertexStageBroadcast (W S width d:ℕ) (tr:BitRoute) : ℕ :=
  strictNat (planeRectFast S (planeFull width 16) width tr) fun r=>
  strictNat (planeColBroadcast S width) fun c=>
    swapMasked (swapMasked W c (d*width)) r (16*d*width)

theorem planeVertexStageBroadcast_eq (W S width d:ℕ) (tr:BitRoute)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    planeVertexStageBroadcast W S width d tr=planeVertexStage W S width d := by
  simp only [planeVertexStageBroadcast,strictNat_eq,planeRectFast_eq _ _ _ _ ht,
    planeColBroadcast_eq,planeVertexStage]

def planeVertexRouteBroadcast (W width:ℕ) (tr:BitRoute):Route→ℕ
  | []=>W
  | (d,S)::rs=>planeVertexStageBroadcast (planeVertexRouteBroadcast W width tr rs) S width d tr

theorem planeVertexRouteBroadcast_eq (W width:ℕ) (tr:BitRoute) (rs:Route)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    planeVertexRouteBroadcast W width tr rs=planeVertexRoute W width rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>rcases r;simp [planeVertexRouteBroadcast,planeVertexRoute,planeVertexStageBroadcast_eq _ _ _ _ _ ht,ih]

#print axioms planeVertexRouteBroadcast_eq
end SelectionProjection.Certificate.WideGeneral
