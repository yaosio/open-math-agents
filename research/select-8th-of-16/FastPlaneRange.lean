import DirectAutoCoverage
namespace SelectionProjection.Certificate.WideGeneral

/-- Convert binary lane-wise sizes to unary key masks by doubling
the range rather than making sixteen independent comparisons. -/
def planeRangeAux (N width:ℕ):ℕ→ℕ
  | 0=>0
  | k+1=>strictNat (planeRangeAux N width k) fun r=>
    strictNat (repeatWord (laneSlice N width k) width k) fun m=>
      (r|||m)|||((r&&&m)<<<(width*2^k))

theorem planeRangeAux_bound (N width k:ℕ):
    planeRangeAux N width k<2^(width*2^k) := by
  induction k with
  | zero=>simp [planeRangeAux,Nat.two_pow_pos]
  | succ k ih=>
    simp only [planeRangeAux,strictNat_eq]
    have hm:=repeatWord_bound' (laneSlice_bound N width k) k
    rw [Nat.pow_succ,Nat.mul_two,Nat.mul_add]
    apply Nat.or_lt_two_pow
    · have h:=Nat.or_lt_two_pow ih hm
      exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Nat.shiftLeft_eq,Nat.pow_add]
      exact (Nat.mul_lt_mul_of_pos_right (Nat.and_lt_two_pow _ hm) (Nat.two_pow_pos _))

theorem planeRangeAux_bit {N width l:ℕ} (hl:l<width) (k i:ℕ) (hi:i<2^k):
    (planeRangeAux N width k).testBit (width*i+l)=decide (i<planeWord N width l k) := by
  induction k generalizing i with
  | zero=>simp [planeRangeAux,planeWord]
  | succ k ih=>
    simp only [planeRangeAux,strictNat_eq,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and]
    let r:=planeRangeAux N width k
    let m:=repeatWord (laneSlice N width k) width k
    have hR:=planeRangeAux_bound N width k
    have hM:=repeatWord_bound' (laneSlice_bound N width k) k
    have hN:=planeWord_bound N width l k
    have hrepeat {j:ℕ} (hj:j<2^k):
        m.testBit (width*j+l)=N.testBit (width*k+l):=by
      unfold m
      rw [repeatWord_bit (laneSlice_bound N width k),laneSlice_bit]
      have hmod:(width*j+l)%width=l:=by rw [Nat.add_mod,Nat.mul_mod];simp [Nat.mod_eq_of_lt hl]
      have hlt:width*j+l<width*2^k:=by
        have h:=Nat.mul_le_mul_left width (show j+1≤2^k by omega)
        rw [Nat.mul_succ] at h;omega
      simp [hmod,hlt,hl]
    rw [planeWord_succ_add]
    by_cases h:i<2^k
    · have hlt:width*i+l<width*2^k:=by
        have hm:=Nat.mul_le_mul_left width (show i+1≤2^k by omega)
        rw [Nat.mul_succ] at hm;omega
      change ((r.testBit (width*i+l)||m.testBit (width*i+l))||
        (decide (width*2^k≤width*i+l)&&
          (r.testBit (width*i+l-width*2^k)&&m.testBit (width*i+l-width*2^k))))=_
      rw [ih i h, hrepeat h]
      -- r.testBit is the left side of ih
      cases e:N.testBit (width*k+l) <;> simp [e,not_le.mpr hlt,h] <;> omega
    · have hi':i-2^k<2^k:=by rw [Nat.pow_succ,Nat.mul_two] at hi;omega
      have hge:width*2^k≤width*i+l:=by
        have hm:=Nat.mul_le_mul_left width (Nat.le_of_not_gt h);omega
      have hshift:width*i+l-width*2^k=width*(i-2^k)+l:=by
        have hmul:=Nat.mul_le_mul_left width (Nat.le_of_not_gt h)
        rw [Nat.mul_sub_left_distrib];omega
      change ((r.testBit (width*i+l)||m.testBit (width*i+l))||
        (decide (width*2^k≤width*i+l)&&
         (r.testBit (width*i+l-width*2^k)&&m.testBit (width*i+l-width*2^k))))=_
      have hr:r.testBit (width*i+l)=false:=Nat.testBit_lt_two_pow
        (hR.trans_le (Nat.pow_le_pow_right (by decide) hge))
      have hm:m.testBit (width*i+l)=false:=Nat.testBit_lt_two_pow
        (hM.trans_le (Nat.pow_le_pow_right (by decide) hge))
      rw [hr,hm,hshift,ih _ hi',hrepeat hi']
      cases e:N.testBit (width*k+l) <;> simp [e,hge] <;> omega

def planeRange16Fast (N width:ℕ):ℕ :=
  planeRangeAux N width 4|||repeatWord (laneSlice N width 4) width 4

theorem packLaneList_bound' (width:ℕ) (xs:List ℕ):
    packLaneList width xs<2^(width*xs.length):=by
  induction xs with
  | nil=>simp [packLaneList]
  | cons a xs ih=>
    simp only [packLaneList,List.length_cons,Nat.mul_succ]
    apply Nat.or_lt_two_pow
    · have hb:(a&&&(2^width-1))<2^width:=Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
      exact hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Nat.shiftLeft_eq,Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

theorem planeRange16Fast_eq (N width:ℕ):planeRange16Fast N width=planeRange16 N width := by
  by_cases hw:width=0
  · subst width
    have hb:=packLaneList_bound' 0 ((List.range 16).map fun i=>planeLT (planeConst 0 5 i) N 0 5)
    simp only [Nat.zero_mul,Nat.pow_zero] at hb
    have he:packLaneList 0 ((List.range 16).map fun i=>planeLT (planeConst 0 5 i) N 0 5)=0:=by omega
    simp [planeRange16Fast,planeRangeAux,strictNat_eq,repeatWord,laneSlice,planeRange16,he]
  have hw':0<width:=Nat.pos_of_ne_zero hw
  have hfast:planeRange16Fast N width<2^(width*16):=by
    unfold planeRange16Fast
    exact Nat.or_lt_two_pow (planeRangeAux_bound N width 4)
      (repeatWord_bound' (laneSlice_bound N width 4) 4)
  have hslow:planeRange16 N width<2^(width*16):=by
    unfold planeRange16
    have h:=packLaneList_bound' width ((List.range 16).map fun i=>planeLT (planeConst width 5 i) N width 5)
    simpa using h
  apply Nat.eq_of_testBit_eq
  intro idx
  by_cases h:idx<width*16
  · let i:=idx/width
    let l:=idx%width
    have hl:l<width:=Nat.mod_lt _ hw'
    have hi:i<16:=by dsimp [i];rw [Nat.div_lt_iff_lt_mul hw'];simpa [Nat.mul_comm] using h
    have hidx:idx=width*i+l:=by dsimp [i,l];exact (Nat.div_add_mod idx width).symm
    rw [hidx]
    unfold planeRange16Fast
    rw [Nat.testBit_or,planeRangeAux_bit hl 4 i hi,repeatWord_bit (laneSlice_bound N width 4)]
    have hmod:(width*i+l)%width=l:=by rw [Nat.add_mod,Nat.mul_mod];simp [Nat.mod_eq_of_lt hl]
    have hlt:width*i+l<width*2^4:=by rw [←hidx];exact h
    simp only [hlt,decide_true,Bool.true_and,hmod,laneSlice_bit,hl]
    let f:=fun i=>planeLT (planeConst width 5 i) N width 5
    have hL:((List.range 16).map f)[i]?=some (f i):=by simp [hi]
    have hh:=congrArg (fun v:ℕ=>v.testBit l) (packLaneList_at (width:=width) hL)
    change (laneSlice (planeRange16 N width) width i).testBit l=_ at hh
    rw [laneSlice_bit,Nat.testBit_and,Nat.testBit_two_pow_sub_one] at hh
    simp only [hl,decide_true,Bool.and_true] at hh
    rw [hh]
    unfold f
    rw [planeLT_bit hl,planeConst_extract hl (by omega:i<2^5),planeWord_succ_add N width l 4]
    cases e:N.testBit (width*4+l) <;> simp [e,hi] <;> omega
  · have hf:=Nat.testBit_lt_two_pow (hfast.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
    have hs:=Nat.testBit_lt_two_pow (hslow.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
    rw [hf,hs]
#print axioms planeRange16Fast_eq
end SelectionProjection.Certificate.WideGeneral
