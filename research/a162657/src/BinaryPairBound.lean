import DyadicCarryCore
namespace BinaryPairBound
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin DenominatorGrid
set_option maxHeartbeats 10000000

theorem valuation_power_le {p x:ℕ} (hp:p.Prime) (hx:0<x):p^(v p x)≤x:=Nat.le_of_dvd hx ((hp.pow_dvd_iff_le_factorization hx.ne').mpr (by rfl))

theorem two_budget {F r a b:ℕ} (hF:0<F) (hr:r.Prime) (hr2:r≠2) (hPay:Den (2^a*r^b)∣F):
    2^a≤F*(r+1)*(b+1)∧r^b<F*2^(a+1) := by
  obtain ⟨hP,hR⟩:=LinearCompanionBound.pair_debts hF Nat.prime_two hr (Ne.symm hr2) hPay
  have hG:0<G r (b+1):=Gpos _ _ (by omega)
  have hV:a≤v 2 F+v 2 (G r (b+1)):=by
    have hh:a≤v 2 (F*G r (b+1)):=(Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_pos hF hG).ne').mp hP
    rwa [v_mul hF hG] at hh
  have hG2:G r 2=r+1:=by simp [G,sum_range_succ,add_comm]
  have hB:=DyadicCarryCore.bound (hr.odd_of_ne_two hr2) (show 0<b+1 by omega)
  rw [hG2] at hB
  have hA:a≤v 2 F+v 2 (r+1)+v 2 (b+1):=by omega
  refine ⟨?_,?_⟩
  · calc
      _≤2^(v 2 F+v 2 (r+1)+v 2 (b+1)):=Nat.pow_le_pow_right (by decide) hA
      _=2^(v 2 F)*2^(v 2 (r+1))*2^(v 2 (b+1)):=by rw [pow_add,pow_add]
      _≤_:=Nat.mul_le_mul (Nat.mul_le_mul (valuation_power_le Nat.prime_two hF) (valuation_power_le Nat.prime_two (Nat.succ_pos r))) (valuation_power_le Nat.prime_two (Nat.succ_pos b))
  · have hG:G 2 (a+1)=2^(a+1)-1:=by simpa using G_sub_one 2 (a+1) (by decide)
    have hLe:=Nat.le_of_dvd (Nat.mul_pos hF (Gpos 2 (a+1) (by omega))) hR
    rw [hG] at hLe
    have hh:0<2^(a+1):=by positivity
    exact hLe.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hF)

theorem triangular_pow (b:ℕ) (hb:2≤b):b*(b+1)≤2*3^(b-1):=by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le hb
  induction t with
  | zero => decide
  | succ t ih =>
    have hstep:(2+(t+1))*(2+(t+1)+1)≤3*((2+t)*(2+t+1)):=by nlinarith
    refine hstep.trans ?_
    have hh:=Nat.mul_le_mul_left 3 (ih (by omega))
    calc
      _≤3*(2*3^(2+t-1)):=hh
      _=_:=by rw [show 2+(t+1)-1=(2+t-1)+1 by omega,pow_succ];ring

def cap (F:ℕ):ℕ:=F*(4*F^2*(8*F^2+1)+1)*(8*F^2+1)+4*F^3

/-- A paid binary/odd-prime two-row cycle, with both exponents positive,
is either a Euclid–Euler perfect block or has an explicit binary-power
bound depending only on its external stock. No prime-distribution
assumption is used. -/
theorem binary_pair_bound {F r a b:ℕ} (hF:0<F) (hr:r.Prime) (hr2:r≠2) (_ha:0<a) (hb:0<b)
    (hPay:Den (2^a*r^b)∣F):2^a≤cap F ∨ (b=1∧r=2^(a+1)-1) := by
  obtain ⟨hA,hR⟩:=two_budget hF hr hr2 hPay
  by_cases hB:b=1
  · subst b
    by_cases hLarge:2*2*F^2 < 2^(a-v 2 F)
    · exact Or.inr ⟨rfl,(LinearCompanionBound.large_linear_companion hF Nat.prime_two hr (Ne.symm hr2) (by simpa using hPay) hLarge).2⟩
    · push Not at hLarge
      left
      have hD:=valuation_power_le Nat.prime_two hF
      by_cases hA':a≤v 2 F
      · have hh:2^a≤F:=(Nat.pow_le_pow_right (by decide) hA').trans hD
        unfold cap
        have hF3: F≤F^3:=Nat.le_self_pow (by decide) _
        have hF4:F^3≤4*F^3:=by omega
        omega
      · have hEq:2^a=2^(v 2 F)*2^(a-v 2 F):=by rw [←pow_add];congr 1;omega
        have hh:2^a≤F*(2*2*F^2):=by rw [hEq];exact Nat.mul_le_mul hD hLarge
        unfold cap
        have hh':2^a≤4*F^3:=by convert hh using 1;ring
        omega
  · have hb2:2≤b:=by omega
    have hr3:3≤r:=by have hh:=hr.two_le;omega
    have hC:r+1≤2*r:=by omega
    have hA':2^a≤F*(2*r)*(b+1):=hA.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC))
    have hR':r^b<4*F^2*r*(b+1):=by
      refine hR.trans_le ?_
      rw [pow_succ]
      calc
        _=(F*2)*2^a:=by ring
        _≤(F*2)*(F*(2*r)*(b+1)):=Nat.mul_le_mul_left _ hA'
        _=_:=by ring
    have hPow:r^(b-1)<4*F^2*(b+1):=by
      apply Nat.lt_of_mul_lt_mul_left
      rw [←pow_succ']
      have hh:r^(b-1+1)=r^b:=by congr 1;omega
      rw [hh]
      convert hR' using 1;ring
    have hTri:=triangular_pow b hb2
    have h3:3^(b-1)≤r^(b-1):=Nat.pow_le_pow_left hr3 _
    have hBD:b*(b+1)<8*F^2*(b+1):=by
      calc
        _≤2*3^(b-1):=hTri
        _<2*(4*F^2*(b+1)):=Nat.mul_lt_mul_of_pos_left (h3.trans_lt hPow) (by decide)
        _=_:=by ring
    have hbB:b<8*F^2:=Nat.lt_of_mul_lt_mul_right hBD
    have hrB:r≤4*F^2*(8*F^2+1):=(Nat.le_self_pow (by omega :b-1≠0) _).trans (hPow.le.trans (Nat.mul_le_mul_left _ (by omega)))
    have hRes:2^a≤F*(4*F^2*(8*F^2+1)+1)*(8*F^2+1):=hA.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
    exact Or.inl (hRes.trans (Nat.le_add_right _ _))

#print axioms two_budget
#print axioms binary_pair_bound
end BinaryPairBound
