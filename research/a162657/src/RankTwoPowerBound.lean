import RankTwoPrimeBound
namespace RankTwoPowerBound
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicBlockWalk RankTwoSaturation RankTwoPrimeBound
set_option maxHeartbeats 10000000

def rowCap (F B:ℕ):ℕ:=8*F^2*B^3

theorem cross_gap_power {F Z p r a b:ℕ} (hF:0<F) (hp:p.Prime) (hr:r.Prime)
    (ha:0<a) (hb:0<b) (hEq:(Z:ℚ)/F=row p a*row r b):r^b≤2*(p^a*(r-1))*F := by
  have hpQ:(2:ℚ)≤p:=by exact_mod_cast hp.two_le
  have hrQ:(2:ℚ)≤r:=by exact_mod_cast hr.two_le
  have hPa:0<p^a:=pow_pos hp.pos _
  have hr1:0<r-1:=by have hh:=hr.two_le;omega
  have hRowP:0<row p a:=(lt_trans zero_lt_one (row_gt_one hp.two_le ha))
  have hLt:(Z:ℚ)/F<row p a*sat r:=by rw [hEq];exact mul_lt_mul_of_pos_left (row_lt_sat hr.two_le) hRowP
  have hTop:row p a*sat r=((G p (a+1)*r:ℕ):ℚ)/(↑(p^a*(r-1)):ℚ):=by
    unfold row sat
    push_cast [Nat.cast_sub hr.pos]
    rw [div_mul_div_comm]
  have hGap:1/((F:ℚ)*(↑(p^a*(r-1)):ℚ))≤row p a*sat r-(Z:ℚ)/F:=by
    rw [hTop]
    exact gap hF (Nat.mul_pos hPa hr1) (by rw [←hTop];exact hLt)
  have hErr:row p a*sat r-(Z:ℚ)/F≤2/(r:ℚ)^b:=by
    rw [hEq,show row p a*sat r-row p a*row r b=row p a*(sat r-row r b) by ring]
    have hBound:row p a≤2:=(row_lt_sat hp.two_le).le.trans (sat_bounds hp.two_le).2
    have hDiff:0≤sat r-row r b:=sub_nonneg.mpr (row_lt_sat hr.two_le).le
    calc
      _≤2*(1/(r:ℚ)^b):=mul_le_mul hBound (row_error_le hr.two_le) hDiff (by norm_num)
      _=_:=by ring
  have hB:=gap_budget hF (Nat.mul_pos hPa hr1) (pow_pos hr.pos b) (C:=2) (by simpa only [Nat.cast_ofNat,Nat.cast_pow] using hGap.trans hErr)
  calc
    _≤2*F*(p^a*(r-1)):=hB
    _=_:=by ring

/-- At least one row cost of a rank-two funded block is bounded by four
times the rational saturation denominator product. -/
theorem one_small_power {F Z p r a b:ℕ} (hF:0<F) (hp:p.Prime) (hr:r.Prime)
    (ha:0<a) (hb:0<b) (hEq:(Z:ℚ)/F=row p a*row r b):
    p^a≤4*F*((p-1)*(r-1)) ∨ r^b≤4*F*((p-1)*(r-1)) := by
  have hp1:0<p-1:=by have hh:=hp.two_le;omega
  have hr1:0<r-1:=by have hh:=hr.two_le;omega
  have hTop: sat p*sat r=((p*r:ℕ):ℚ)/(↑((p-1)*(r-1)):ℚ):=by
    unfold sat
    push_cast [Nat.cast_sub hp.pos,Nat.cast_sub hr.pos]
    rw [div_mul_div_comm]
  have hLt:(Z:ℚ)/F<sat p*sat r:=by
    rw [hEq]
    calc
      _<sat p*row r b:=mul_lt_mul_of_pos_right (row_lt_sat hp.two_le) (zero_lt_one.trans (row_gt_one hr.two_le hb))
      _≤_:=mul_le_mul_of_nonneg_left (row_lt_sat hr.two_le).le (zero_le_one.trans (sat_bounds hp.two_le).1)
  have hGap:1/((F:ℚ)*(↑((p-1)*(r-1)):ℚ))≤sat p*sat r-(Z:ℚ)/F:=by
    rw [hTop]
    exact gap hF (Nat.mul_pos hp1 hr1) (by rw [←hTop];exact hLt)
  have hErr:sat p*sat r-(Z:ℚ)/F≤2/(p:ℚ)^a+2/(r:ℚ)^b:=by
    rw [hEq,show sat p*sat r-row p a*row r b=(sat p-row p a)*sat r+row p a*(sat r-row r b) by ring]
    have hRa:0≤sat p-row p a:=sub_nonneg.mpr (row_lt_sat hp.two_le).le
    have hRb:0≤sat r-row r b:=sub_nonneg.mpr (row_lt_sat hr.two_le).le
    have hSa:=sat_bounds hp.two_le
    have hSr:=sat_bounds hr.two_le
    have hRowP:row p a≤2:=(row_lt_sat hp.two_le).le.trans hSa.2
    have h1:=mul_le_mul (row_error_le (a:=a) hp.two_le) hSr.2 (by linarith :0≤sat r) (by positivity :0≤1/(p:ℚ)^a)
    have h2:=mul_le_mul hRowP (row_error_le (a:=b) hr.two_le) hRb (by norm_num :0≤(2:ℚ))
    calc
      _≤1/(p:ℚ)^a*2+2*(1/(r:ℚ)^b):=add_le_add h1 h2
      _=_:=by ring
  by_contra! hNo
  let L:=4*F*((p-1)*(r-1))
  have hL:0<L:=by unfold L;positivity
  have hLQ:0<(L:ℚ):=by exact_mod_cast hL
  have hPa:(L:ℚ)<(p:ℚ)^a:=by exact_mod_cast hNo.1
  have hRb:(L:ℚ)<(r:ℚ)^b:=by exact_mod_cast hNo.2
  have h1:2/(p:ℚ)^a<2/(L:ℚ):=(div_lt_div_iff₀ (pow_pos (by exact_mod_cast hp.pos) _) hLQ).2 (by linarith)
  have h2:2/(r:ℚ)^b<2/(L:ℚ):=(div_lt_div_iff₀ (pow_pos (by exact_mod_cast hr.pos) _) hLQ).2 (by linarith)
  have hEqL:2/(L:ℚ)+2/(L:ℚ)=1/((F:ℚ)*(↑((p-1)*(r-1)):ℚ)):=by
    unfold L
    push_cast
    field_simp
    norm_num
  linarith

/-- Uniform explicit bound on each prime power in a nonperfect two-prime
paid block, even when both rows have arbitrary powers. -/
theorem pair_power_bound {F Z p r a b:ℕ} (hF:0<F) (hZ:0<Z) (hp:p.Prime) (hr:r.Prime)
    (hpr:p≤r) (ha:0<a) (hb:0<b) (hAnchor:p≤2*(F+1))
    (hEq:(Z:ℚ)/F=row p a*row r b):
    (p^a≤rowCap F (primeCap F)∧r^b≤rowCap F (primeCap F)) ∨ (p=2∧b=1∧r=2^(a+1)-1) := by
  rcases prime_bound hF hZ hp hr hpr ha hb hAnchor hEq with hR|hPerfect
  · left
    let B:=primeCap F
    have hpB:p≤B:=hpr.trans hR
    have hrB:r≤B:=hR
    have hP1:p-1≤B:=by omega
    have hR1:r-1≤B:=by omega
    have hL:4*F*((p-1)*(r-1))≤4*F*B^2:=by rw [pow_two];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hP1 hR1)
    have hF1:1≤F:=by omega
    have hB1:1≤B:=by unfold B primeCap;omega
    have hLcap:4*F*B^2≤rowCap F B:=by
      unfold rowCap
      calc
        _≤(2*F*B)*(4*F*B^2):=by rw [mul_comm (2*F*B)];exact Nat.le_mul_of_pos_right _ (by positivity)
        _=_:=by ring
    rcases one_small_power hF hp hr ha hb hEq with hP|hRpow
    · have hpPow:p^a≤4*F*B^2:=hP.trans hL
      have hQ:=cross_gap_power hF hp hr ha hb hEq
      refine ⟨hpPow.trans hLcap,hQ.trans ?_⟩
      unfold rowCap
      calc
        _≤2*((4*F*B^2)*B)*F:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hpPow hR1))
        _=_:=by ring
    · have hrPow:r^b≤4*F*B^2:=hRpow.trans hL
      have hP:=cross_gap_power hF hr hp hb ha (by rw [hEq,mul_comm])
      refine ⟨hP.trans ?_,hrPow.trans hLcap⟩
      unfold rowCap
      calc
        _≤2*((4*F*B^2)*B)*F:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hrPow hP1))
        _=_:=by ring
  · exact Or.inr hPerfect

#print axioms one_small_power
#print axioms pair_power_bound
end RankTwoPowerBound
