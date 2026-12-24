import IndexTranspose
namespace SelectionProjection.Certificate

theorem splitAtBit (x p:ℕ) :
    x=2^(p+1)*(x/2^(p+1))+2^p*(x/2^p%2)+x%2^p := by
  have h0:=Nat.mod_add_div x (2^p)
  have h1:=Nat.mod_add_div (x/2^p) 2
  have h2:(x/2^p)/2=x/2^(p+1):=by rw [Nat.div_div_eq_div_mul,Nat.pow_succ]
  calc
    x=x%2^p+2^p*(x/2^p):=h0.symm
    _=2^(p+1)*(x/2^(p+1))+2^p*(x/2^p%2)+x%2^p:=by
      conv_lhs => rw [←h1,h2]
      rw [Nat.pow_succ]
      ring

theorem xorPow_bit (x p i:ℕ) :
    (x^^^2^p).testBit i=(x.testBit i ^^ decide (p=i)) := by
  rw [Nat.testBit_xor]
  simp [Nat.testBit_two_pow,eq_comm]

theorem xorPow_eq (x p:ℕ) :
    x^^^2^p=if x.testBit p then x-2^p else x+2^p := by
  let y:=x^^^2^p
  have hq:y/2^(p+1)=x/2^(p+1):=by
    dsimp [y]
    rw [Nat.xor_div_two_pow,show 2^p/2^(p+1)=0 from Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by omega : p<p+1)),Nat.xor_zero]
  have hr:y%2^p=x%2^p:=by simp [y,Nat.xor_mod_two_pow]
  have hx:=splitAtBit x p
  have hy:=splitAtBit y p
  rw [hq,hr] at hy
  have hbit:y.testBit p=!(x.testBit p):=by simp [y,xorPow_bit]
  have bx:=Nat.mod_lt (x/2^p) (by decide : 0<2)
  have by':=Nat.mod_lt (y/2^p) (by decide : 0<2)
  cases h:x.testBit p with
  |false=>
    have b0:x/2^p%2=0:=by
      rw [Nat.testBit_eq_decide_div_mod_eq] at h
      simp only [decide_eq_false_iff_not] at h
      omega
    have b1:y/2^p%2=1:=by
      rw [h] at hbit
      simpa [Nat.testBit_eq_decide_div_mod_eq] using hbit
    simp only [b0,Nat.mul_zero,Nat.add_zero] at hx
    rw [b1,Nat.mul_one] at hy
    change y=x+2^p
    omega
  |true=>
    have b1:x/2^p%2=1:=by simpa [Nat.testBit_eq_decide_div_mod_eq] using h
    have b0:y/2^p%2=0:=by
      rw [h,Nat.testBit_eq_decide_div_mod_eq] at hbit
      simp at hbit
      omega
    rw [b1,Nat.mul_one] at hx
    simp only [b0,Nat.mul_zero,Nat.add_zero] at hy
    change y=x-2^p
    omega

#print axioms xorPow_eq
end SelectionProjection.Certificate
