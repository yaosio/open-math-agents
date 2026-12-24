import PlaneAdd
import PopCount16
namespace SelectionProjection.Certificate.WideGeneral
open Finset MaskGeneral

/-- A single bitplane, viewed as a five-bit integer per lane. -/
theorem planeWord_single {A width l i:ℕ} (hl:l<width):
    planeWord (laneSlice A width i) width l 5=
      if A.testBit (width*i+l) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp:p=0
  · subst p
    rw [planeWord_bit,laneSlice_bit]
    simp only [Nat.mul_zero,Nat.zero_add,hl,decide_true,Bool.and_true]
    cases A.testBit (width*i+l) <;> decide
  · have hpos:0<p:=by omega
    have hge:width≤width*p+l:=by
      have h:=Nat.mul_le_mul_left width (show 1≤p by omega)
      simp at h
      omega
    have hfalse:(laneSlice A width i).testBit (width*p+l)=false:=
      Nat.testBit_lt_two_pow ((laneSlice_bound A width i).trans_le (Nat.pow_le_pow_right (by decide) hge))
    rw [planeWord_bit,hfalse]
    have h1:(1:ℕ).testBit p=false:=Nat.testBit_lt_two_pow (by
      have hh:=Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) hpos
      simpa using hh)
    cases A.testBit (width*i+l) <;> simp [h1]

def planePop (A width:ℕ):ℕ→ℕ
  | 0=>0
  | n+1=>(planeAddAux (planePop A width n) (laneSlice A width n) width 0 5).1

theorem planePop_sound {A width l n:ℕ} (hl:l<width) (hn:n≤16):
    planeWord (planePop A width n) width l 5=
      bitCountRange n (planeWord A width l n) := by
  induction n with
  |zero=>simp [planePop,planeWord,bitCountRange,planeWord_bit]
  |succ n ih=>
    have hi:=ih (by omega)
    have hh:=planeAddAux_lane
      (A:=planePop A width n) (B:=laneSlice A width n) (carry:=0) hl (Nat.two_pow_pos _) 5
    dsimp only at hh
    rw [hi,planeWord_single hl] at hh
    simp only [Nat.zero_testBit,if_false,Nat.add_zero] at hh
    have hb:bitCountRange n (planeWord A width l n)≤n:=by
      unfold bitCountRange
      calc
        ∑ i∈Finset.range n, (if (planeWord A width l n).testBit i then 1 else 0)
          ≤ ∑ _i∈Finset.range n,1 := Finset.sum_le_sum (fun i _=>by split <;> omega)
        _=n:=by simp
    have hcarry:(planeAddAux (planePop A width n) (laneSlice A width n) width 0 5).2.testBit l=false:=by
      cases h:(planeAddAux (planePop A width n) (laneSlice A width n) width 0 5).2.testBit l
      · rfl
      · rw [h] at hh
        norm_num at hh
        cases e:A.testBit (width*n+l) <;> simp [e] at hh <;> omega
    rw [hcarry] at hh
    simp at hh
    rw [planePop,hh]
    unfold bitCountRange
    rw [Finset.sum_range_succ]
    apply congrArg₂ (·+·)
    · apply Finset.sum_congr rfl
      intro i hi'
      have hii:=Finset.mem_range.mp hi'
      simp [planeWord_bit,hii,show i<n+1 by omega]
    · simp [planeWord_bit]

theorem planePop16_count {A width l n:ℕ} (hl:l<width) (hn:n≤16)
    (hb:planeWord A width l 16<2^n):
    planeWord (planePop A width 16) width l 5=
      countFin n (fun i=> (planeWord A width l 16).testBit i.val) := by
  rw [planePop_sound hl (by decide : 16≤16)]
  have h:planeWord A width l 16&&&(2^n-1)=planeWord A width l 16:=by
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hb]
  rw [←h,←pop16_sound,pop16_cropped_sound hn,h]

#print axioms planePop_sound
#print axioms planePop16_count
end SelectionProjection.Certificate.WideGeneral
