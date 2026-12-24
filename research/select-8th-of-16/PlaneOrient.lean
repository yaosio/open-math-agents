import PlaneRecordFields
namespace SelectionProjection.Certificate.WideGeneral

def planeBitRoute (W width:ℕ):BitRoute→ℕ
  | []=>W
  | (d,M)::rs=>swapMasked (planeBitRoute W width rs) (planeConst width 256 M) (d*width)

theorem planeBitRoute_extract {W width l:ℕ} {rs:BitRoute}
    (hl:l<width) (h:∀ r∈rs,r.2<<<r.1<2^256 ∧ r.2&&&r.2<<<r.1=0):
    planeWord (planeBitRoute W width rs) width l 256=
      bitRouteWord (planeWord W width l 256) rs := by
  induction rs with
  | nil=>rfl
  | cons x rs ih=>
    rcases x with ⟨d,M⟩
    have hv:=h (d,M) List.mem_cons_self
    have hb:M<2^256:=by
      have hh:M≤M<<<d:=by rw [Nat.shiftLeft_eq];exact Nat.le_mul_of_pos_right M (Nat.two_pow_pos _)
      exact hh.trans_lt hv.1
    have hc:=planeConst_extract hl hb
    rw [planeBitRoute,planeWord_swap hl (by rw [hc];exact hv.1) (by rw [hc];exact hv.2),
      hc,ih (fun r hr=>h r (List.mem_cons_of_mem _ hr)),bitRouteWord]

def planeTranspose (W width:ℕ):ℕ:=planeBitRoute W width transposeRoute

theorem planeTranspose_extract {W width l:ℕ} (hl:l<width):
    planeWord (planeTranspose W width) width l 256=
      transposeWord16 (planeWord W width l 256) := by
  apply planeBitRoute_extract hl
  intro r hr
  simp [transposeRoute] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> decide +kernel

def planeOrient (W R width:ℕ):ℕ :=
  let M:=repeatWord R width 8
  (W&&&(planeFull width 256^^^M))|||((planeTranspose W width)&&&M)

theorem planeOrient_extract {W R width l:ℕ} (hl:l<width) (hR:R<2^width):
    planeWord (planeOrient W R width) width l 256=
      if R.testBit l then transposeWord16 (planeWord W width l 256)
      else planeWord W width l 256 := by
  have htrans:=planeTranspose_extract (W:=W) hl
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp:p<256
  · have hm:(repeatWord R width 8).testBit (width*p+l)=R.testBit l:=by
      rw [repeatWord_bit hR]
      have hpos:width*p+l<width*256:=by
        have hmult:=Nat.mul_le_mul_left width (show p+1≤256 by omega)
        rw [Nat.mul_succ] at hmult
        omega
      have hmod:(width*p+l)%width=l:=by
        rw [Nat.add_mod,Nat.mul_mod]; simp [Nat.mod_eq_of_lt hl]
      simp [hpos,hmod]
    have hf:(planeFull width 256).testBit (width*p+l)=true:=by
      simp [planeFull,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
      have hmult:=Nat.mul_le_mul_left width (show p+1≤256 by omega)
      rw [Nat.mul_succ] at hmult
      omega
    have ht:=congrArg (fun x:ℕ=>x.testBit p) htrans
    rw [planeWord_bit] at ht
    simp only [hp,decide_true,Bool.true_and] at ht
    rw [planeWord_bit]
    simp only [hp,decide_true,Bool.true_and,planeOrient,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,hm,hf,ht]
    cases h:R.testBit l <;> simp [h,planeWord_bit,hp]
  · have ht:=Nat.testBit_lt_two_pow ((planeWord_bound (planeTranspose W width) width l 256).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega:256≤p)))
    rw [htrans] at ht
    cases h:R.testBit l <;> simp [h,planeWord_bit,hp,ht]

#print axioms planeOrient_extract
end SelectionProjection.Certificate.WideGeneral
