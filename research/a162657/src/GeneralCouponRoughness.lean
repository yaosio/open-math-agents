import RootPairObstruction
namespace GeneralCouponRoughness
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 8000000

/-- If a target is missing, after absorbing the original reverse
carry the next shifted p length is necessarily q-quiet. -/
theorem shifted_quiet {p q a b:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (hNo:¬∃ m:ℕ,0<m∧Den m=p^a*q^b):
    ¬q∣G p (a+v p (G q (b+1))+2):=by
  let x:=a+v p (G q (b+1))
  have hActive:q∣G p (x+1):=by
    by_contra h
    have hZero:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd h
    have hD:=ShallowPairBox.ledger_to_den (p:=p) (q:=q) (a:=a) (b:=b) (x:=x) (y:=b)
      hp hq (ne_of_lt hpq) rfl (by omega)
    exact hNo ⟨p^x*q^b,Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _),hD⟩
  exact next_quiet hq (Nat.not_dvd_of_pos_of_lt hp.pos hpq) hActive

/-- A q-neutral unit coupon at the adjusted p length works even when
the original q row carries into p. -/
theorem neutral_close {p q a b H:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (ha:0<a) (hb:0<b) (hH:0<H) (hHC:H.Coprime (p*q))
    (hP:v p (sig H)=1) (hQ:v q (sig H)=0)
    (hPay:Den H∣G p (a+v p (G q (b+1))+2))
    (hQuiet:¬q∣G p (a+v p (G q (b+1))+2)):
    ∃ m:ℕ,0<m∧Den m=p^a*q^b:=by
  let x:=a+v p (G q (b+1))+1
  have hz:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd hQuiet
  have hm:0<p^x*q^b*H:=Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH
  exact ⟨p^x*q^b*H,hm,(PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr
    ⟨by unfold x;omega,by omega,hPay.trans (dvd_mul_right _ _)⟩⟩

/-- All low-charge roots of a missing target's shifted source stock
must collide at q, without assuming the reverse row was originally
quiet. This sharpens the old finite-period roughness bound. -/
theorem low_root_collision {p q a b T r:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b)
    (hT:0<T) (hTC:T.Coprime (p*q)) (hRatio:sig T*2=p*T)
    (hOdd:Odd (a+v p (G q (b+1))+2)) (hAvoid:(G p (a+v p (G q (b+1))+2)).Coprime T)
    (hNo:¬∃m:ℕ,0<m∧Den m=p^a*q^b)
    (hr:r.Prime) (hrPay:r∣G p (a+v p (G q (b+1))+2))
    (hLow:v p (r+1)≤1):
    q∣r+1∧2*q≤r+1:=by
  let A:=a+v p (G q (b+1))
  let F:=G p (A+2)
  have hF:0<F:=Gpos _ _ (by omega)
  have hQuiet:=shifted_quiet hp hq hpq hNo
  obtain ⟨hr2,hrp,hrq,hrT⟩:=RootPairObstruction.eligible (a:=A) hp hq hp3 hOdd hQuiet hAvoid hr hrPay
  have hrC:=RootPairCoupon.root_coprime hp hq hr hrp hrq
  have hQ:q∣r+1:=by
    by_contra hn
    have hz:v q (sig r)=0:=by rw [sigprime hr];exact Nat.factorization_eq_zero_of_not_dvd hn
    by_cases h0:v p (r+1)=0
    · have h0':v p (sig r)=0:=by rwa [sigprime hr]
      obtain ⟨hRT,hRTC,hRP,hRQ,hRD⟩:=RootPairCoupon.neutral_amplify hp hq hpq hp3 hT hTC hRatio
        hr.pos hrC hrT hF hrPay h0' (RootPairCoupon.prime_even_sigma hr hr2)
      exact hNo (neutral_close hp hq hpq ha hb hRT hRTC hRP (hRQ.trans hz) hRD hQuiet)
    · have hU:v p (sig r)=1:=by rw [sigprime hr];omega
      have hD:=UniformNeutralShift.debt_of_paid hr.pos hF (dvd_mul_of_dvd_left hrPay (sig r))
      exact hNo (neutral_close hp hq hpq ha hb hr.pos hrC hU hz hD hQuiet)
  have hE:2∣r+1:=Nat.dvd_of_mod_eq_zero (by have hh:=Nat.odd_iff.mp (hr.odd_of_ne_two hr2);omega)
  have hC:(2:ℕ).Coprime q:=(Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  exact ⟨hQ,Nat.le_of_dvd (Nat.succ_pos _) (hC.mul_dvd_of_dvd_of_dvd hE hQ)⟩

/-- No divisor length l≥2 of the adjusted shifted row can have
p^l<2q when a witness is missing. This gives a logarithmically growing
roughness threshold in q for every target exponent, including reverse
active rows, with only amplifier-support avoidance as hypothesis. -/
theorem logarithmic_roughness {p q a b T l:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b)
    (hT:0<T) (hTC:T.Coprime (p*q)) (hRatio:sig T*2=p*T)
    (hOdd:Odd (a+v p (G q (b+1))+2)) (hAvoid:(G p (a+v p (G q (b+1))+2)).Coprime T)
    (hNo:¬∃m:ℕ,0<m∧Den m=p^a*q^b)
    (hl:2≤l) (hlD:l∣a+v p (G q (b+1))+2):
    2*q≤G p l+1∧2*q≤p^l:=by
  obtain ⟨r,hr,hrD,hLow⟩:=RootPairObstruction.low_root hp (by omega) hl
  have hFund:G p l∣G p (a+v p (G q (b+1))+2):=by obtain ⟨k,hk⟩:=hlD;rw [hk];exact period_funding (dvd_refl _)
  have hR:=low_root_collision hp hq hpq hp3 ha hb hT hTC hRatio hOdd hAvoid hNo hr (hrD.trans hFund) hLow
  have hrle:=Nat.le_of_dvd (Gpos p l (by omega)) hrD
  have hGeom:=PairGateContraction.geom_lt hp.two_le l
  omega
#print axioms shifted_quiet
#print axioms low_root_collision
#print axioms logarithmic_roughness
end GeneralCouponRoughness
