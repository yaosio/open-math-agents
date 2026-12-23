import SmoothCouponLowerBound
namespace RoughStockSmoothBarrier
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 5000000

/-- A smooth helper bank cannot use any prime factors in the rough
part C of the stock. The lower bound applies to the smooth part U
alone, regardless of magnitude of C. -/
theorem bound {H p U C:ℕ} (hH:0<H) (hp:p.Prime) (hp3:3≤p) (hU:0<U)
    (hS:∀r∈H.primeFactors,r<p) (hC:∀r:ℕ,r.Prime → (r ∣ C) → p ≤ r)
    (hP:p∣sig H) (hPay:H∣(U*C)*sig H):
    p<4*U^2:=by
  have hCop:H.Coprime C:=by
    show H.gcd C=1
    by_contra! hn
    obtain ⟨r,hr,hd⟩:=Nat.exists_prime_and_dvd hn
    have hRH:=hd.trans (Nat.gcd_dvd_left H C)
    have hRC:=hd.trans (Nat.gcd_dvd_right H C)
    have hM:r∈H.primeFactors:=Nat.mem_primeFactors.mpr ⟨hr,hRH,hH.ne'⟩
    exact (not_le_of_gt (hS r hM)) (hC r hr hRC)
  have hPayU:H∣U*sig H:=hCop.dvd_of_dvd_mul_left (by
    calc
      H∣(U*C)*sig H:=hPay
      _=C*(U*sig H):=by ring)
  exact SmoothCouponLowerBound.prime_lt_four_stock_sq hH hp hp3 hU hS hP hPayU

/-- In particular no p-smooth source-only helper is available for
q+1=2C with C entirely p-rough, for p≥17. This is a structural class
of failures, not a denominator-outlaw theorem. -/
theorem no_length_two {H p q C:ℕ} (hH:0<H) (hp:p.Prime) (hp17:17≤p)
    (hEq:q+1=2*C) (hS:∀r∈H.primeFactors,r<p)
    (hC:∀r:ℕ,r.Prime → (r ∣ C) → p ≤ r) (hP:p∣sig H):
    ¬H∣G q 2*sig H:=by
  intro hPay
  have hG:G q 2=q+1:=by simp [G]
  rw [hG,hEq] at hPay
  have hB:=bound hH hp (by omega) (by decide :0<(2:ℕ)) hS hC hP hPay
  omega

#print axioms bound
#print axioms no_length_two
end RoughStockSmoothBarrier
