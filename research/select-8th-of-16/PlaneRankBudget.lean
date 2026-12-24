import PlaneRecordFields
namespace SelectionProjection.Certificate.WideGeneral

def planeEqMasked (A B R width n:ℕ):Bool :=
  decide ((A^^^B)&&&repeatWord R width n=0)

theorem planeEqMasked_sound {A B R width l n bits:ℕ}
    (hl:l<width) (hR:R<2^width) (hr:R.testBit l=true) (hb:bits≤2^n)
    (h:planeEqMasked A B R width n=true):
    planeWord A width l bits=planeWord B width l bits := by
  simp only [planeEqMasked,decide_eq_true_eq] at h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i<bits
  · have hpos:width*i+l<width*2^n:=by
      have hm:=Nat.mul_le_mul_left width (show i+1≤2^n by omega)
      rw [Nat.mul_succ] at hm
      omega
    have hmod:(width*i+l)%width=l:=by
      rw [Nat.add_mod,Nat.mul_mod]; simp [Nat.mod_eq_of_lt hl]
    have hmask:(repeatWord R width n).testBit (width*i+l)=true:=by
      rw [repeatWord_bit hR]
      simp [hpos,hmod,hr]
    have he:=congrArg (fun z:ℕ=>z.testBit (width*i+l)) h
    simp only [Nat.testBit_and,Nat.testBit_xor,hmask,Bool.and_true,Nat.zero_testBit] at he
    simp only [planeWord_bit,hi,decide_true,Bool.true_and]
    cases a:A.testBit (width*i+l) <;> cases b:B.testBit (width*i+l) <;> simp [a,b] at he ⊢
  · simp [planeWord_bit,hi]

theorem planeRankCheck_sound {J K M Sum Next R width l:ℕ}
    (hl:l<width) (hr:R<2^width)
    (hAdd:planeAddCheck J K Sum width 5=true)
    (hNext:planeAddCheck Sum (planeConst width 5 1) Next width 5=true)
    (hRev:planeEqMasked M Next R width 3=true)
    (hFwd:planeEqMasked J K (planeFullMask width^^^R) width 3=true):
    planeWord K width l 5=
      if R.testBit l then planeWord M width l 5-1-planeWord J width l 5 else planeWord J width l 5 := by
  cases e:R.testBit l
  · have hb:planeFullMask width^^^R<2^width:=by
      apply Nat.xor_lt_two_pow _ hr
      simp [planeFullMask,Nat.shiftLeft_eq,Nat.two_pow_pos]
    have ht:(planeFullMask width^^^R).testBit l=true:=by
      simp [Nat.testBit_xor,planeFullMask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hl,e]
    have he:=planeEqMasked_sound hl hb ht (by decide :5≤2^3) hFwd
    simpa [e] using he.symm
  · have ha:=planeAddCheck_sound hl hAdd
    have hb:=planeAddCheck_sound hl hNext
    rw [planeConst_extract hl (by decide :1<2^5)] at hb
    have hm:=planeEqMasked_sound hl hr e (by decide :5≤2^3) hRev
    simp [e]
    omega

theorem planeBudgetCheck_sound {B QB Next width l:ℕ}
    (hl:l<width)
    (hNext:planeAddCheck QB (planeConst width 5 2) Next width 5=true)
    (hLess:planeLessAllCheck B Next width 5 (planeFullMask width)=true):
    planeWord B width l 5-1≤planeWord QB width l 5 := by
  have ha:=planeAddCheck_sound hl hNext
  rw [planeConst_extract hl (by decide :2<2^5)] at ha
  have hh:=planeLessAllCheck_sound hl
    (by simp [planeFullMask,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hl]) hLess
  omega

#print axioms planeRankCheck_sound
#print axioms planeBudgetCheck_sound
end SelectionProjection.Certificate.WideGeneral
