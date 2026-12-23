import RankTwoSaturation
namespace RankTwoPrimeBound
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicBlockWalk RankTwoSaturation
set_option maxHeartbeats 10000000

def primeCap (F:ℕ):ℕ:=4*F*(F+1)+1

theorem row_minus_one {p a:ℕ} (hp:2≤p):row p a-1≤1/((p:ℚ)-1):=by
  have hR:row p a≤sat p:=(row_lt_sat hp).le
  have hpQ:(2:ℚ)≤p:=by exact_mod_cast hp
  have hp1:(p:ℚ)-1≠0:=by linarith
  have hEq:sat p-1=1/((p:ℚ)-1):=by unfold sat;field_simp;ring
  linarith

theorem row_error_le {p a:ℕ} (hp:2≤p):sat p-row p a≤1/(p:ℚ)^a:=by
  rw [row_error hp]
  have hpQ:(2:ℚ)≤p:=by exact_mod_cast hp
  have hd:0<(p:ℚ)^a:=by positivity
  apply div_le_div_of_nonneg_left zero_le_one hd
  nlinarith

/-- A paid two-prime block of fixed external stock F either is perfect
or both prime bases are bounded by an explicit quadratic in F. -/
theorem prime_bound {F Z p r a b:ℕ} (hF:0<F) (hZ:0<Z) (hp:p.Prime) (hr:r.Prime)
    (hpr:p≤r) (ha:0<a) (hb:0<b) (hAnchor:p≤2*(F+1))
    (hEq:(Z:ℚ)/F=row p a*row r b):r≤primeCap F ∨ (p=2∧b=1∧r=2^(a+1)-1) := by
  have hpN:=hp.two_le
  have hrN:=hr.two_le
  let t:ℚ:=(Z:ℚ)/F
  have hFp:0<(F:ℚ):=by exact_mod_cast hF
  have hpQ:(2:ℚ)≤p:=by exact_mod_cast hp.two_le
  have hrQ:(2:ℚ)≤r:=by exact_mod_cast hr.two_le
  have hP0:0<(p:ℚ)-1:=by linarith
  have hR0:0<(r:ℚ)-1:=by linarith
  have ha1:=row_gt_one hp.two_le ha
  have hb1:=row_gt_one hr.two_le hb
  have hSa:=sat_bounds hp.two_le
  have hSb:=sat_bounds hr.two_le
  have hRa:=row_lt_sat (a:=a) hp.two_le
  have hRb:=row_lt_sat (a:=b) hr.two_le
  by_cases hSat:t=sat p
  · exact Or.inr (equal_saturation hp hr ha hb (hEq.symm.trans hSat))
  left
  have hLtRa:row p a<t:=by
    rw [show t=row p a*row r b from hEq]
    nlinarith
  rcases lt_or_gt_of_ne hSat with hLt|hGt
  · have hGap:1/((F:ℚ)*((p:ℚ)-1))≤sat p-t:=by
      have h:=gap hF (show 0<p-1 by omega) (show (Z:ℚ)/F<(p:ℚ)/(↑(p-1):ℚ) by simpa [t,sat,Nat.cast_sub hp.pos] using hLt)
      simpa [t,sat,Nat.cast_sub hp.pos] using h
    have hUpper:sat p-t≤1/(((p:ℚ)-1)*(p:ℚ)^a):=by rw [←row_error hp.two_le];linarith
    have hPow:p^a≤F:=by
      have h:=gap_budget hF (show 0<p-1 by omega) (Nat.mul_pos (show 0<p-1 by omega) (pow_pos hp.pos a)) (C:=1) (by simpa [Nat.cast_mul,Nat.cast_sub hp.pos,Nat.cast_pow] using hGap.trans hUpper)
      simp only [one_mul] at h
      apply Nat.le_of_mul_le_mul_left _ (show 0<p-1 by omega)
      simpa [mul_comm] using h
    have hGap':1/((p:ℚ)^a*F)≤t-row p a:=by
      have hh:=gap (pow_pos hp.pos a) hF (by simpa [row,t,Nat.cast_pow] using hLtRa)
      simpa [row,t,Nat.cast_pow] using hh
    have hUpper':t-row p a≤2/((r:ℚ)-1):=by
      change (Z:ℚ)/F-row p a≤_
      rw [hEq,show row p a*row r b-row p a=row p a*(row r b-1) by ring]
      have hErr:=row_minus_one (a:=b) hr.two_le
      have hRow:row p a≤2:=hRa.le.trans hSa.2
      calc
        _≤2*(1/((r:ℚ)-1)):=mul_le_mul hRow hErr (by linarith) (by norm_num)
        _=_:=by ring
    have hrBound:r-1≤2*p^a*F:=gap_budget (pow_pos hp.pos a) hF (show 0<r-1 by omega) (C:=2) (by simpa [Nat.cast_sub hr.pos,Nat.cast_pow] using hGap'.trans hUpper')
    have hRF:2*p^a*F≤2*F^2:=by rw [pow_two,←mul_assoc];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPow)
    unfold primeCap
    have hh:=hrBound.trans hRF
    have hCap:2*F^2≤4*F*(F+1):=by
      calc
        _=(2*F)*F:=by ring
        _≤_:=Nat.mul_le_mul (by omega) (by omega)
    omega
  · have hGap:1/(((p:ℚ)-1)*F)≤t-sat p:=by
      have h:=gap (show 0<p-1 by omega) hF (show (p:ℚ)/(↑(p-1):ℚ)<(Z:ℚ)/F by simpa [t,sat,Nat.cast_sub hp.pos] using hGt)
      simpa [t,sat,Nat.cast_sub hp.pos] using h
    have hUpper:t-sat p≤2/((r:ℚ)-1):=by
      change (Z:ℚ)/F-sat p≤_
      rw [hEq]
      have hMul:row p a*row r b≤sat p*row r b:=mul_le_mul_of_nonneg_right hRa.le (by linarith)
      have hErr:=row_minus_one (a:=b) hr.two_le
      have hB:sat p*(row r b-1)≤2*(1/((r:ℚ)-1)):=mul_le_mul hSa.2 hErr (by linarith) (by norm_num)
      calc
        _≤sat p*row r b-sat p:=sub_le_sub_right hMul _
        _=sat p*(row r b-1):=by ring
        _≤2*(1/((r:ℚ)-1)):=hB
        _=_:=by ring
    have hrBound:r-1≤2*(p-1)*F:=gap_budget (show 0<p-1 by omega) hF (show 0<r-1 by omega) (C:=2) (by simpa [Nat.cast_sub hp.pos,Nat.cast_sub hr.pos] using hGap.trans hUpper)
    have hRF:2*(p-1)*F≤4*F*(F+1):=by
      have hpB:p-1≤2*(F+1):=by omega
      calc
        _≤2*(2*(F+1))*F:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpB)
        _=_:=by ring
    unfold primeCap
    have hh:=hrBound.trans hRF
    omega

#print axioms prime_bound
end RankTwoPrimeBound
