import FastScalarOps
namespace SelectionProjection.Certificate.WideGeneral
open Finset

/-- Count 16 input flags with a balanced adder tree of small widths,
rather than 16 successive five-bit additions. -/
def planePopTree (A width off:ℕ):ℕ→ℕ
  | 0=>laneSlice A width off
  | k+1=>
    strictNat (planePopTree A width off k) fun a=>
    strictNat (planePopTree A width (off+2^k) k) fun b=>
      (planeAddAuxStrict a b width 0 (k+2)).1

theorem planePopTree_bound (A width off k:ℕ):
    planePopTree A width off k<2^(width*(k+1)) := by
  cases k with
  | zero=>simpa [planePopTree] using laneSlice_bound A width off
  | succ k=>simp only [planePopTree,strictNat_eq,planeAddAuxStrict_eq]
            exact (planeAddAux_bound _ _ _ _ (Nat.two_pow_pos _) _).1

theorem planeWord_extend {A width l n:ℕ} (hl:l<width) (h:A<2^(width*n)):
    planeWord A width l (n+1)=planeWord A width l n := by
  rw [planeWord_succ_add]
  have hh:A.testBit (width*n+l)=false:=Nat.testBit_lt_two_pow
    (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [hh]

theorem flag_sum_bound (A width l off n:ℕ):
    (∑ i∈Finset.range n,if A.testBit (width*(off+i)+l) then 1 else 0)≤n := by
  calc
    _≤∑ _i∈Finset.range n,1:=Finset.sum_le_sum fun i hi=>by split <;> omega
    _=n:=by simp

theorem planePopTree_lane {A width l:ℕ} (hl:l<width) (off k:ℕ):
    planeWord (planePopTree A width off k) width l (k+1)=
      ∑ i∈Finset.range (2^k),if A.testBit (width*(off+i)+l) then 1 else 0 := by
  induction k generalizing off with
  | zero=>
    simp only [planePopTree,Nat.zero_add,Nat.pow_zero,Finset.sum_range_one]
    rw [planeWord_succ_add]
    simp only [planeWord,Nat.mul_zero,Nat.zero_add,Nat.pow_zero,laneSlice_bit,hl,decide_true,Bool.and_true,Nat.zero_add,Nat.add_zero]
  | succ k ih=>
    simp only [planePopTree,strictNat_eq,planeAddAuxStrict_eq]
    let x:=planePopTree A width off k
    let y:=planePopTree A width (off+2^k) k
    have hx:=ih off
    have hy:=ih (off+2^k)
    have hx':planeWord x width l (k+2)=planeWord x width l (k+1):=
      planeWord_extend hl (planePopTree_bound A width off k)
    have hy':planeWord y width l (k+2)=planeWord y width l (k+1):=
      planeWord_extend hl (planePopTree_bound A width (off+2^k) k)
    have hsum:=planeAddAux_lane (A:=x) (B:=y) (carry:=0) hl (Nat.two_pow_pos _) (k+2)
    dsimp only at hsum
    rw [hx',hy'] at hsum
    simp only [x,y,hx,hy,Nat.zero_testBit,Bool.false_eq_true,if_false,Nat.add_zero] at hsum
    have hxb:=flag_sum_bound A width l off (2^k)
    have hyb:=flag_sum_bound A width l (off+2^k) (2^k)
    have hcarry:(planeAddAux x y width 0 (k+2)).2.testBit l=false:=by
      cases h:(planeAddAux x y width 0 (k+2)).2.testBit l
      · rfl
      · rw [h] at hsum
        simp only [if_true,Nat.pow_succ] at hsum
        have hh:=Nat.add_le_add hxb hyb
        have hp:=Nat.two_pow_pos k
        exfalso; omega
    rw [hcarry] at hsum
    simp only [Bool.false_eq_true,if_false,Nat.add_zero] at hsum
    change planeWord (planeAddAux x y width 0 (k+2)).1 width l (k+2)=_
    rw [hsum,Nat.pow_succ,Nat.mul_two,Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.add_assoc]

theorem planePop_bound (A width n:ℕ):planePop A width n<2^(width*5):=by
  cases n with
  | zero=>simp [planePop,Nat.two_pow_pos]
  | succ n=>simp only [planePop]
            exact (planeAddAux_bound _ _ _ _ (Nat.two_pow_pos _) 5).1

theorem planePopTree16_eq (A width:ℕ):
    planePopTree A width 0 4=planePop A width 16 := by
  have hf:=planePopTree_bound A width 0 4
  have hs:=planePop_bound A width 16
  apply Nat.eq_of_testBit_eq
  intro idx
  by_cases h:idx<width*5
  · have hp:0<width:=by omega
    let l:=idx%width
    let p:=idx/width
    have hl:l<width:=Nat.mod_lt _ hp
    have hq:p<5:=by dsimp [p];rw [Nat.div_lt_iff_lt_mul hp];simpa [Nat.mul_comm] using h
    have hi:idx=width*p+l:=by dsimp [p,l];exact (Nat.div_add_mod idx width).symm
    have h1:=planePopTree_lane (A:=A) hl 0 4
    have h2:=planePop_sound (A:=A) hl (by decide:16≤16)
    have heq:planeWord (planePopTree A width 0 4) width l 5=planeWord (planePop A width 16) width l 5:=by
      rw [h1,h2];unfold bitCountRange
      apply Finset.sum_congr rfl
      intro i hi
      have hi':i<16:=Finset.mem_range.mp hi
      simp [planeWord_bit,hi']
    have hh:=congrArg (fun v:ℕ=>v.testBit p) heq
    rw [hi]
    simpa [planeWord_bit,hq] using hh
  · have hf':planePopTree A width 0 4<2^(width*5):=hf
    rw [Nat.testBit_lt_two_pow (hf'.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))),
      Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))]

#print axioms planePopTree16_eq
end SelectionProjection.Certificate.WideGeneral
