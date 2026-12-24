import IndexSwap
namespace SelectionProjection.Certificate

def idxMask (t a b:ℕ):ℕ := idxOne t a &&& idxZero t b

def idxSwapIndex (a b x:ℕ):ℕ :=
  if x.testBit a = x.testBit b then x else x^^^2^a^^^2^b

def swapCoord (a b i:ℕ):ℕ := if i=a then b else if i=b then a else i

theorem idxSwapIndex_bit {a b x i:ℕ} (hab:a≠b) :
    (idxSwapIndex a b x).testBit i=x.testBit (swapCoord a b i) := by
  unfold idxSwapIndex swapCoord
  by_cases h:x.testBit a=x.testBit b
  · rw [if_pos h]
    by_cases ha:i=a
    · subst i; simp [h]
    · by_cases hb:i=b
      · subst i; simp [hab.symm, h]
      · simp [ha,hb]
  · rw [if_neg h,xorPow_bit,xorPow_bit]
    by_cases ha:i=a
    · subst i
      cases ha:x.testBit a <;> cases hb:x.testBit b <;> simp_all [hab.symm]
    · by_cases hb:i=b
      · subst i
        cases ha':x.testBit a <;> cases hb':x.testBit b <;> simp_all [hab]
      · simp [ha,hb,Ne.symm ha,Ne.symm hb]

theorem idxSwapIndex_bound {t a b x:ℕ} (ha:a<t) (hb:b<t) (hx:x<2^t) :
    idxSwapIndex a b x<2^t := by
  unfold idxSwapIndex
  split
  · exact hx
  · exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) ha))
      (Nat.pow_lt_pow_right (by decide) hb)

theorem idxMask_bit {t a b x:ℕ} (ha:a<t) (hb:b<t) :
    (idxMask t a b).testBit x=
      (decide (x<2^t) && x.testBit a && !(x.testBit b)) := by
  rw [idxMask,Nat.testBit_and,idxOne_bit ha,idxZero_bit hb]
  cases decide (x<2^t) <;> simp

theorem idxSwapIndex_low {a b x:ℕ} (hab:a<b)
    (ha:x.testBit a=true) (hb:x.testBit b=false) :
    idxSwapIndex a b x=x+(2^b-2^a) := by
  have hge:2^a≤x:=by
    by_contra! h
    have hf:=Nat.testBit_lt_two_pow h
    rw [ha] at hf
    contradiction
  have hge':2^a≤2^b:=Nat.pow_le_pow_right (by decide) hab.le
  have hh:(x^^^2^a).testBit b=false:=by simp [xorPow_bit,hb,hab.ne]
  unfold idxSwapIndex
  rw [if_neg (by simp [ha,hb]),xorPow_eq (x^^^2^a) b,hh]
  rw [xorPow_eq x a,ha]
  simp
  omega

theorem idxSwapIndex_high {a b x:ℕ} (hab:a<b)
    (ha:x.testBit a=false) (hb:x.testBit b=true) :
    idxSwapIndex a b x=x-(2^b-2^a) := by
  have hge:2^b≤x:=by
    by_contra! h
    have hf:=Nat.testBit_lt_two_pow h
    rw [hb] at hf
    contradiction
  have hge':2^a≤2^b:=Nat.pow_le_pow_right (by decide) hab.le
  have hh:(x^^^2^b).testBit a=false:=by simp [xorPow_bit,ha,hab.ne.symm]
  unfold idxSwapIndex
  rw [if_neg (by simp [ha,hb]),Nat.xor_assoc,Nat.xor_comm (2^a) (2^b),←Nat.xor_assoc,
    xorPow_eq (x^^^2^b) a,hh]
  rw [xorPow_eq x b,hb]
  simp
  have hBA:2^b-(2^b-2^a)=2^a:=Nat.sub_sub_self hge'
  calc
    x-2^b+2^a = x-2^b+(2^b-(2^b-2^a)) := by rw [hBA]
    _ = x-(2^b-2^a) := Nat.sub_add_sub_cancel hge (Nat.sub_le _ _)

theorem idxMask_shift_bit {t a b x:ℕ} (hab:a<b) (hb:b<t) :
    (idxMask t a b<<<(2^b-2^a)).testBit x=
      (decide (x<2^t) && !(x.testBit a) && x.testBit b) := by
  have ha:a<t:=by omega
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft,idxMask_bit ha hb,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨hd,⟨hy,hya⟩,hyb⟩
    let y:=x-(2^b-2^a)
    have hxy:idxSwapIndex a b y=x:=by rw [idxSwapIndex_low hab hya hyb];omega
    have hx:=idxSwapIndex_bound ha hb hy
    have hia:=idxSwapIndex_bit (x:=y) (i:=a) hab.ne
    have hib:=idxSwapIndex_bit (x:=y) (i:=b) hab.ne
    rw [hxy] at hx hia hib
    simp [swapCoord,hab.ne.symm] at hia hib
    refine ⟨⟨hx,?_⟩,?_⟩
    · simpa [swapCoord] using hia.trans hyb
    · simpa [swapCoord,hab.ne.symm] using hib.trans hya
  · rintro ⟨⟨hx,hxa⟩,hxb⟩
    let y:=idxSwapIndex a b x
    have hxy:y=x-(2^b-2^a):=idxSwapIndex_high hab hxa hxb
    have hy:=idxSwapIndex_bound ha hb hx
    have hia:=idxSwapIndex_bit (x:=x) (i:=a) hab.ne
    have hib:=idxSwapIndex_bit (x:=x) (i:=b) hab.ne
    simp [swapCoord,hab.ne.symm] at hia hib
    have hge:2^b≤x:=by
      by_contra! h
      have hf:=Nat.testBit_lt_two_pow h
      rw [hxb] at hf
      contradiction
    refine ⟨(Nat.sub_le _ _).trans hge,⟨?_,?_⟩,?_⟩
    · exact hxy ▸ hy
    · rw [←hxy]
      simpa [swapCoord] using hia.trans hxb
    · rw [←hxy]
      simpa [swapCoord,hab.ne.symm] using hib.trans hxa

def idxSwap (W t a b:ℕ):ℕ := swapMasked W (idxMask t a b) (2^b-2^a)

theorem idxSwap_bit {W t a b x:ℕ} (hab:a<b) (hb:b<t) (hx:x<2^t) :
    (idxSwap W t a b).testBit x=W.testBit (idxSwapIndex a b x) := by
  have ha:a<t:=by omega
  have hd:¬((idxMask t a b).testBit x=true ∧
      (idxMask t a b<<<(2^b-2^a)).testBit x=true):=by
    intro h
    simp only [idxMask_bit ha hb,idxMask_shift_bit hab hb,hx,decide_true,Bool.true_and,Bool.and_eq_true,Bool.not_eq_true] at h
    have hf:=h.2.1
    simp [h.1.1] at hf
  rw [idxSwap,swapMasked_bit _ _ _ _ hd,idxMask_bit ha hb,idxMask_shift_bit hab hb]
  simp only [hx,decide_true,Bool.true_and]
  cases hxa:x.testBit a <;> cases hxb:x.testBit b
  · simp [hxa,hxb,idxSwapIndex]
  · simp [hxa,hxb,idxSwapIndex_high hab hxa hxb]
  · simp [hxa,hxb,idxSwapIndex_low hab hxa hxb,Nat.add_comm]
  · simp [hxa,hxb,idxSwapIndex]

#print axioms idxSwap_bit
end SelectionProjection.Certificate
