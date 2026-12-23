import CofundedCompanionCharge
namespace RankTwoExponentBudget
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000

/-- In any paid two-prime block, the first exponent's excess over its
external valuation is bounded by the *other prime's stock*, not by the
entire residual. The only exception is a removable Mersenne perfect
block. This makes exact rank-two search practical. -/
theorem excess_bound {F p r a b:ℕ} (hF:0<F) (hp:p.Prime) (hr:r.Prime) (hne:p≠r) (hb:0<b)
    (hPay:Den (p^a*r^b)∣F):
    p^(a-v p F)≤4*(r^(v r F))^3*p^(v p F+1) ∨ (p=2∧b=1∧r=2^(a+1)-1) := by
  let A:=v p F
  let C:=r^(v r F)
  have hC:0<C:=pow_pos hr.pos _
  by_cases hA:a≤A
  · left
    rw [show a-v p F=0 by exact Nat.sub_eq_zero_of_le hA,pow_zero]
    have h1:0<r^(v r F):=pow_pos hr.pos _
    have h2:0<p^(v p F+1):=pow_pos hp.pos _
    have hh:0<4*(r^(v r F))^3*p^(v p F+1):=by positivity
    omega
  · have hEq:A+1+(a-A)=a+1:=by omega
    obtain ⟨hP,hR⟩:=LinearCompanionBound.pair_debts hF hp hr hne hPay
    have hG1:0<G r (b+1):=Gpos _ _ (by omega)
    have hG2:0<G p (a+1):=Gpos _ _ (by omega)
    have hPval:a≤v p F+v p (G r (b+1)):=by
      have hh:a≤v p (F*G r (b+1)):=(hp.pow_dvd_iff_le_factorization (Nat.mul_pos hF hG1).ne').mp hP
      rwa [v_mul hF hG1] at hh
    have hRval:b≤v r F+v r (G p (a+1)):=by
      have hh:b≤v r (F*G p (a+1)):=(hr.pow_dvd_iff_le_factorization (Nat.mul_pos hF hG2).ne').mp hR
      rwa [v_mul hF hG2] at hh
    have hCredit:p^(a-A)∣G r (b+1):=(hp.pow_dvd_iff_le_factorization hG1.ne').mpr (by change a-A≤v p (G r (b+1));unfold A;omega)
    have hPayC:r^b∣C*G p (a+1):=by
      apply (hr.pow_dvd_iff_le_factorization (Nat.mul_pos hC hG2).ne').mpr
      change b≤v r (C*G p (a+1))
      rw [v_mul hC hG2]
      unfold C
      rw [v_qpow hr,if_pos rfl]
      exact hRval
    rw [←hEq] at hPayC
    rcases CofundedCompanionCharge.bound_or_mersenne hp hr hC (by omega :0<A+1) hb hPayC hCredit with hBound|⟨hp2,hb1,hr1⟩
    · exact Or.inl hBound
    · exact Or.inr ⟨hp2,hb1,by rwa [hEq] at hr1⟩

/-- If the companion is absent from external stock, the anchor exponent
is at most twice its stock valuation plus three, unless perfect. -/
theorem unstocked_companion {F p r a b:ℕ} (hF:0<F) (hp:p.Prime) (hr:r.Prime) (hne:p≠r) (hb:0<b)
    (hR:¬r∣F) (hPay:Den (p^a*r^b)∣F):
    a≤2*(v p F)+3 ∨ (p=2∧b=1∧r=2^(a+1)-1) := by
  rcases excess_bound hF hp hr hne hb hPay with h|h
  · left
    rw [show v r F=0 from Nat.factorization_eq_zero_of_not_dvd hR,pow_zero,one_pow,mul_one] at h
    by_contra! hA
    have hLe:v p F+4≤a-v p F:=by omega
    have hh:p^(v p F+4)≤p^(a-v p F):=Nat.pow_le_pow_right hp.pos hLe
    have hP:4*p^(v p F+1)<p^(v p F+4):=by
      have hh:2^3≤p^3:=Nat.pow_le_pow_left hp.two_le _
      calc
        _=p^(v p F+1)*4:=by ring
        _<p^(v p F+1)*p^3:=Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hp.pos _)
        _=_:=by rw [←pow_add]
    exact (not_lt_of_ge h) (hP.trans_le hh)
  · exact Or.inr h

#print axioms excess_bound
#print axioms unstocked_companion
end RankTwoExponentBudget
