import RankThreeSaturationComplete
namespace ThreeRowReveal
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open CyclicBlockWalk RankTwoSaturation RankTwoPrimeBound
set_option maxHeartbeats 12000000

def tag (p e C:ℕ):ℕ:=if p^(e+1)≤C then 2 else if p≤C then 1 else 0
def apNum (p e C:ℕ):ℕ:=if p^(e+1)≤C then G p (e+1) else if p≤C then p else 1
def apDen (p e C:ℕ):ℕ:=if p^(e+1)≤C then p^e else if p≤C then p-1 else 1
def ap (p e C:ℕ):ℚ:=(apNum p e C:ℚ)/apDen p e C

theorem tag_le (p e C:ℕ):tag p e C≤2:=by unfold tag;split_ifs <;> omega
theorem tag_mono {p e C D:ℕ} (h: C≤D):tag p e C≤tag p e D:=by
  unfold tag
  split_ifs <;> omega
theorem tag_full {p e C:ℕ} (h:tag p e C=2):p^(e+1)≤C:=by
  unfold tag at h
  split_ifs at h <;> omega
theorem ap_full {p e C:ℕ} (h:p^(e+1)≤C):ap p e C=row p e:=by simp [ap,apNum,apDen,row,h]
theorem ap_base {p e C:ℕ} (hp:2≤p) (hF:¬p^(e+1)≤C) (hB:p≤C):ap p e C=sat p:=by
  simp [ap,apNum,apDen,sat,hF,hB,Nat.cast_sub (by omega :1≤p)]
theorem ap_none {p e C:ℕ} (hF:¬p^(e+1)≤C) (hB:¬p≤C):ap p e C=1:=by simp [ap,apNum,apDen,hF,hB]

theorem den_pos_le {p e C:ℕ} (hp:2≤p) (hC:0<C):0<apDen p e C∧apDen p e C≤C:=by
  unfold apDen
  split_ifs with hF hB
  · exact ⟨pow_pos (by omega) _,(Nat.pow_le_pow_right (by omega :0<p) (by omega :e≤e+1)).trans hF⟩
  · exact ⟨by omega,by omega⟩
  · exact ⟨by decide,by omega⟩

theorem ap_bounds {p e C:ℕ} (hp:2≤p) (he:0<e):1≤ap p e C∧ap p e C≤2:=by
  by_cases hF:p^(e+1)≤C
  · rw [ap_full hF]
    exact ⟨(row_gt_one hp he).le,(row_lt_sat hp).le.trans (sat_bounds hp).2⟩
  by_cases hB:p≤C
  · rw [ap_base hp hF hB];exact sat_bounds hp
  · rw [ap_none hF hB];norm_num

/-- If the base/power classification is unchanged at a much
larger threshold D, the old approximation error is at most 2/D. -/
theorem error_same {p e C D:ℕ} (hp:2≤p) (he:0<e) (hD:0<D)
    (hEq:tag p e C=tag p e D):|row p e-ap p e C|≤(2:ℚ)/D:=by
  have hDQ:0<(D:ℚ):=by exact_mod_cast hD
  by_cases hF:p^(e+1)≤C
  · rw [ap_full hF,sub_self,abs_zero];positivity
  by_cases hB:p≤C
  · have hFD:¬p^(e+1)≤D:=by
      intro hh; unfold tag at hEq;simp [hF,hB,hh] at hEq
    rw [ap_base hp hF hB,abs_of_neg (sub_neg.mpr (row_lt_sat hp)),neg_sub,row_error hp]
    have hpq:(2:ℚ)≤p:=by exact_mod_cast hp
    have hPow:0<(p:ℚ)^e:=pow_pos (by linarith) _
    have hDen:0<((p:ℚ)-1)*(p:ℚ)^e:=mul_pos (by linarith) hPow
    have hLT:(D:ℚ)<(p:ℚ)^(e+1):=by exact_mod_cast (lt_of_not_ge hFD)
    rw [pow_succ] at hLT
    apply (div_le_div_iff₀ hDen hDQ).mpr
    nlinarith
  · have hBD:¬p≤D:=by
      intro hh
      unfold tag at hEq
      simp [hF,hB] at hEq
      split_ifs at hEq
    rw [ap_none hF hB,abs_of_nonneg (sub_nonneg.mpr (row_gt_one hp he).le)]
    have hpq:(2:ℚ)≤p:=by exact_mod_cast hp
    have hLE:(D:ℚ)≤(p:ℚ)-1:=by
      have hh:(D:ℚ)≤((p-1:ℕ):ℚ):=by exact_mod_cast (show D≤p-1 by omega)
      rwa [Nat.cast_sub (by omega :1≤p)] at hh
    have hGap:1/((p:ℚ)-1)≤2/(D:ℚ):=by
      apply (div_le_div_iff₀ (by linarith) hDQ).mpr
      linarith
    exact (row_minus_one hp).trans hGap

#print axioms error_same
end ThreeRowReveal
