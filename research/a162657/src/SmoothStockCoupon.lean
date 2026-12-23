import ThirteenFourStock
namespace SmoothStockCoupon
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open UniformPoweredDescendantSteering
set_option maxHeartbeats 6000000
/-- One stock coupon works simultaneously for every larger target
prime that avoids its support and numerator. The condition on b is
exact divisibility of the geometric stock, not an order hypothesis. -/
theorem family {H p q a b:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (ha:0<a) (hb:0<b)
    (hH:0<H) (hCP:H.Coprime p) (hCQ:H.Coprime q)
    (hP:v p (sig H)=1) (hQ:v q (sig H)=0)
    (hPay:Den H∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  have hC:H.Coprime (p*q):=Nat.coprime_mul_iff_right.mpr ⟨hCP,hCQ⟩
  have hSig1:sig 1=1:=by simp [sig]
  have hVQ1:v q (sig 1)=0:=by rw [hSig1];simp [v]
  have hVP1:v p (sig 1)=0:=by rw [hSig1];simp [v]
  have hDiff:v p (sig 1)%g≠v p (sig H)%g:=by
    rw [hVP1,hP,Nat.zero_mod,Nat.mod_eq_of_lt (by omega :1<g)]
    decide
  have hh:Den 1∣G q (b+v q (sig 1)+1):=by
    have hd:Den 1=1:=by unfold Den;rw [den_gcd (by decide :0<(1:ℕ)),hSig1];decide
    rw [hd]
    exact one_dvd _
  exact two_modes hp hq hpq ha hb hg hGate (by decide :0<(1:ℕ)) hH
    (Nat.coprime_one_left _) hC (hVQ1.trans hQ.symm) hDiff hh (by rw [hVQ1,add_zero];exact hPay)

/-- For the fully smooth case, the same H gives a joint infinite
family in q and both exponents, with no computation on q. -/
theorem smooth_family {H p q a b:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (ha:0<a) (hb:0<b) (hH:0<H) (hCP:H.Coprime p)
    (hP:v p (sig H)=1)
    (hSmooth:∀r:ℕ,r.Prime→p<r→¬r∣H*sig H)
    (hPay:Den H∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hN:=hSmooth q hq hpq
  have hC:H.Coprime q:=((hq.coprime_iff_not_dvd).mpr
    (fun hd=>hN (dvd_mul_of_dvd_left hd _))).symm
  have hQ:v q (sig H)=0:=Nat.factorization_eq_zero_of_not_dvd
    (fun hd=>hN (dvd_mul_of_dvd_right hd _))
  exact family hp hq hpq ha hb hH hCP hC hP hQ hPay

#print axioms smooth_family
end SmoothStockCoupon
