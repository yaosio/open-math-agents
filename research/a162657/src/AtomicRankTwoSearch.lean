import RankTwoExponentBudget
namespace AtomicRankTwoSearch
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 8000000

/-- If either row of a paid pair is independently affordable, the block
can be split into successive paid prime-power steps without changing
its product or final residual. Thus search needs genuinely coupled
pairs only when BOTH individual debts exceed the current stock. -/
theorem split_paid {F p r a b:ℕ} (hF:0<F) (hp:p.Prime) (hr:r.Prime) (hne:p≠r)
    (hPay:Den (p^a*r^b)∣F) (hFirst:p^a∣F):
    let Z:=F*G p (a+1)/p^a
    Z*p^a=F*G p (a+1) ∧ r^b∣Z := by
  let Z:=F*G p (a+1)/p^a
  have hp0:0<p^a:=pow_pos hp.pos _
  have hr0:0<r^b:=pow_pos hr.pos _
  have hC:(p^a).Coprime (r^b):=((Nat.coprime_primes hp hr).mpr hne).pow _ _
  have hD:p^a∣F*G p (a+1):=dvd_mul_of_dvd_left hFirst _
  have hDen:Den (p^a)∣F:=by rwa [OneCarrierDonor.den_prime_pow hp]
  have hNext:Den (r^b)∣F*sig (p^a)/p^a:=(ResidualPoweredCoupon.append_iff hF hp0 hr0 hC hDen).mp hPay
  rw [gpow hp,OneCarrierDonor.den_prime_pow hr] at hNext
  exact ⟨Nat.div_mul_cancel hD,hNext⟩

/-- Once a target prime is spent, future disjoint blocks cannot remove
any residual occurrence of it, including internally cyclic blocks. -/
theorem preserve_earlier_prime {p Z Z' H:ℕ} (hp:p.Prime) (hN:¬p∣H) (hP:p∣Z)
    (hEq:Z'*H=Z*sig H):p∣Z' := by
  have hD:p∣Z'*H:=by rw [hEq];exact dvd_mul_of_dvd_left hP _
  exact (hp.dvd_mul.mp hD).resolve_right hN

/-- In an accepting paid block, all of a target prime's current external
credit and its internal credit must be consumed in that one block. -/
theorem target_cost {p Z Z' H:ℕ} (hp:p.Prime) (hZ:0<Z) (hZ':0<Z') (hH:0<H)
    (hQuiet:¬p∣Z') (hEq:Z'*H=Z*sig H):v p H=v p Z+v p (sig H) := by
  have h:=congrArg (v p) hEq
  rw [v_mul hZ' hH,v_mul hZ (sig_pos hH),show v p Z'=0 from Nat.factorization_eq_zero_of_not_dvd hQuiet,zero_add] at h
  exact h

#print axioms split_paid
#print axioms preserve_earlier_prime
#print axioms target_cost
end AtomicRankTwoSearch
