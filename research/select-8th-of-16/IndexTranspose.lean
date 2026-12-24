import PlaneRoute
namespace SelectionProjection.Certificate

/-- Periodic index-bit mask. Unlike a stored word, this is generated in
logarithmically many doublings. -/
def idxZero (t p:ℕ):ℕ :=
  repeatWord ((1<<<(1<<<p))-1) (1<<<(p+1)) (t-p-1)

def idxOne (t p:ℕ):ℕ :=
  repeatWord (((1<<<(1<<<p))-1)<<<(1<<<p)) (1<<<(p+1)) (t-p-1)

theorem idxZero_bit {t p x:ℕ} (hp:p<t) :
    (idxZero t p).testBit x=(decide (x<2^t) && !(x.testBit p)) := by
  unfold idxZero
  simp only [Nat.shiftLeft_eq,Nat.one_mul]
  have hb:2^(2^p)-1<2^(2^(p+1)):=by
    have h:=Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (Nat.lt_succ_self p)
    have h':2^(2^p)<2^(2^(p+1)):=Nat.pow_lt_pow_right (by decide) h
    exact (Nat.sub_le _ _).trans_lt h'
  rw [repeatWord_bit hb,Nat.testBit_two_pow_sub_one,Nat.testBit_eq_decide_div_mod_eq]
  have hh:2^(p+1)*2^(t-p-1)=2^t:=by
    rw [←Nat.pow_add]
    congr 1
    omega
  rw [hh]
  have he: x%2^(p+1)<2^p ↔ x/2^p%2≠1 := by
    rw [Nat.pow_succ]
    have h:=Nat.mod_mul_right_div_self x (2^p) 2
    have hmod:=Nat.mod_lt (x/2^p) (by decide : 0<2)
    constructor
    · intro hx
      have hd:=Nat.div_eq_of_lt hx
      omega
    · intro hx
      have hd:x/2^p%2=0:=by omega
      rw [←h] at hd
      have hh':x%(2^p*2)/2^p<1:=by omega
      have hh'':x%(2^p*2)<1*2^p:=(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p)).mp hh'
      simpa using hh''
  have hdec:decide (x%2^(p+1)<2^p)=!decide (x/2^p%2=1):=by
    by_cases h:x/2^p%2=1 <;> simp [h,he]
  rw [hdec]

theorem idxOne_bit {t p x:ℕ} (hp:p<t) :
    (idxOne t p).testBit x=(decide (x<2^t) && x.testBit p) := by
  unfold idxOne
  simp only [Nat.shiftLeft_eq,Nat.one_mul]
  have hb:(2^(2^p)-1)*2^(2^p)<2^(2^(p+1)):=by
    rw [show (2:ℕ)^(p+1)=2^p+2^p by rw [Nat.pow_succ,Nat.mul_two],Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.two_pow_pos _)
  rw [repeatWord_bit hb]
  rw [show (2^(2^p)-1)*2^(2^p)=((2^(2^p)-1)<<<2^p) by rw [Nat.shiftLeft_eq],Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  have hh:2^(p+1)*2^(t-p-1)=2^t:=by
    rw [←Nat.pow_add]
    congr 1
    omega
  rw [hh]
  have hz:x%2^(p+1)<2^(p+1):=Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlt:x%2^(p+1)-2^p<2^p:=by rw [Nat.pow_succ,Nat.mul_two] at hz;omega
  simp only [hlt,decide_true,Bool.and_true]
  have hz0:=idxZero_bit (x:=x) hp
  unfold idxZero at hz0
  simp only [Nat.shiftLeft_eq,Nat.one_mul] at hz0
  have hb0:2^(2^p)-1<2^(2^(p+1)):=by
    have h:=Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (Nat.lt_succ_self p)
    exact (Nat.sub_le _ _).trans_lt (Nat.pow_lt_pow_right (by decide) h)
  rw [repeatWord_bit hb0,Nat.testBit_two_pow_sub_one,hh] at hz0
  have hd:decide (2^p≤x%2^(p+1)) = !decide (x%2^(p+1)<2^p):=by
    by_cases h:x%2^(p+1)<2^p
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.le_of_not_gt h]
  rw [hd]
  by_cases h:x<2^t <;> simp [h] at hz0 ⊢
  exact hz0

#print axioms idxOne_bit
#print axioms idxZero_bit
end SelectionProjection.Certificate
