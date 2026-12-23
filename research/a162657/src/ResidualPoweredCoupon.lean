import SquarefreeLayerSharp
namespace ResidualPoweredCoupon
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 8000000

/-- Exact external debt is equivalent to funding the full block using
the source stock and its own numerator. -/
theorem paid_iff {R F:ℕ} (hR:0<R) (hF:0<F):Den R∣F↔R∣F*sig R:=by
  refine ⟨?_,UniformNeutralShift.debt_of_paid hR hF⟩
  intro h
  have hD:∀r,v r (Den R)≤v r F:=(Nat.factorization_le_iff_dvd (den_pos (U:=sig R) hR).ne' hF.ne').mpr h
  apply (Nat.factorization_le_iff_dvd hR.ne' (Nat.mul_pos hF (sig_pos hR)).ne').mp
  intro r
  change v r R≤v r (F*sig R)
  rw [v_mul hF (sig_pos hR)]
  have hh:=hD r
  rw [den_v hR (sig_pos hR)] at hh
  omega

/-- The exact residual stock after a funded block R is F*σ(R)/R.
A disjoint powered block H can be added iff its own debt fits this
residual. No double-counting of consumed numerator credits. -/
theorem append_iff {F R H:ℕ} (hF:0<F) (hR:0<R) (hH:0<H) (hRH:R.Coprime H)
    (hPaid:Den R∣F):
    Den (R*H)∣F ↔ Den H∣(F*sig R)/R:=by
  have hRpaid: R∣F*sig R:=(paid_iff hR hF).mp hPaid
  let Z:=F*sig R/R
  have hZeq:Z*R=F*sig R:=Nat.div_mul_cancel hRpaid
  have hZ:0<Z:=by have hP:=Nat.mul_pos hF (sig_pos hR);by_contra h;have hz:Z=0:=Nat.eq_zero_of_not_pos h;rw [hz,zero_mul] at hZeq;exact hP.ne' hZeq.symm
  rw [paid_iff (Nat.mul_pos hR hH) hF,paid_iff hH hZ,sigmul hRH,
    show F*(sig R*sig H)=R*(Z*sig H) by rw [←mul_assoc,←hZeq];ring]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left hR,Nat.mul_dvd_mul_left R⟩

theorem single_paid {p q a b S R:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hR2:R.Coprime 2)
    (hPay:Den R∣G q (b+v q (G 2 S)+v q (sig R)+1))
    (hRes:2^(S-1)∣sig R)
    (hQuiet:¬q∣G p (a+v p (G q (b+v q (G 2 S)+v q (sig R)+1))+v p (sig R)+v p (G 2 S)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let k:=v q (G 2 S)
  let t:=v q (sig R)
  let y:=b+k+t
  let x:=a+v p (G q (y+1))+v p (sig R)+v p (G 2 S)
  let H:=2^(S-1)*R
  have hH:0<H:=Nat.mul_pos (pow_pos (by decide) _) hR
  have hC2:(2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right
    ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
  have hHC:H.Coprime (p*q):=(hC2.pow_left _).mul_left hRC
  have hSig:sig H=G 2 S*sig R:=by
    unfold H
    rw [sigmul (hR2.symm.pow_left _),gpow Nat.prime_two,show S-1+1=S by omega]
  have hF:0<G q (y+1):=Gpos _ _ (by omega)
  have hRpaid:R∣G q (y+1)*sig R:=(paid_iff hR hF).mp hPay
  have h2paid:2^(S-1)∣G q (y+1)*sig R:=dvd_mul_of_dvd_right hRes _
  have hPaid:H∣G q (y+1)*sig R:=(hR2.symm.pow_left _).mul_dvd_of_dvd_of_dvd h2paid hRpaid
  have hPaid':H∣G q (y+1)*sig H:=by
    rw [hSig]
    exact hPaid.trans (by
      rw [show G q (y+1)*(G 2 S*sig R)=G 2 S*(G q (y+1)*sig R) by ring]
      exact dvd_mul_left _ _)
  have hDebt:=UniformNeutralShift.debt_of_paid hH hF hPaid'
  have hVq:v q (sig H)=k+t:=by rw [hSig,v_mul (Gpos _ _ hS) (sig_pos hR)]
  have hVp:v p (sig H)=v p (G 2 S)+v p (sig R):=by rw [hSig,v_mul (Gpos _ _ hS) (sig_pos hR)]
  have hQz:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd hQuiet
  exact ⟨p^x*q^y*H,Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH,
    (PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr
    ⟨by unfold x;omega,by unfold y;omega,hDebt.trans (dvd_mul_left _ _)⟩⟩

theorem choice_paid {p q a b S R U c g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S) (_hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hR:0<R) (hU:0<U) (hRC:R.Coprime (p*q)) (hUC:U.Coprime (p*q))
    (hR2:R.Coprime 2) (hU2:U.Coprime 2)
    (hRP:Den R∣G q (b+v q (G 2 S)+c+1)) (hUP:Den U∣G q (b+v q (G 2 S)+c+1))
    (hRQ:v q (sig R)=c) (hUQ:v q (sig U)=c)
    (hRB:2^(S-1)∣sig R) (hUB:2^(S-1)∣sig U)
    (hDiff:v p (sig R)%g≠v p (sig U)%g):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let B:=b+v q (G 2 S)+c+1
  let X:=a+v p (G q B)+v p (G 2 S)+1
  by_cases hRbad:g∣a+v p (G q B)+v p (sig R)+v p (G 2 S)+1
  · have hUgood:¬g∣a+v p (G q B)+v p (sig U)+v p (G 2 S)+1:=by
      intro hUbad
      have h1: g∣X+v p (sig R):=by
        unfold X
        rwa [show a+v p (G q B)+v p (G 2 S)+1+v p (sig R)=a+v p (G q B)+v p (sig R)+v p (G 2 S)+1 by omega]
      have h2: g∣X+v p (sig U):=by
        unfold X
        rwa [show a+v p (G q B)+v p (G 2 S)+1+v p (sig U)=a+v p (G q B)+v p (sig U)+v p (G 2 S)+1 by omega]
      have he:Nat.ModEq g (X+v p (sig R)) (X+v p (sig U)):=
        (Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr h2).symm
      exact hDiff (Nat.ModEq.add_left_cancel' X he)
    exact single_paid hp hq hpq hp3 ha hb hS hU hUC hU2 (by rwa [hUQ]) hUB
      (by rw [hUQ];exact fun h=>hUgood ((hGate _).mp h))
  · exact single_paid hp hq hpq hp3 ha hb hS hR hRC hR2 (by rwa [hRQ]) hRB
      (by rw [hRQ];exact fun h=>hRbad ((hGate _).mp h))

/-- A funded arbitrary powered block H may be added from the *residual*
stock, not just from unused prime factors of the original row. If
it is q-neutral and changes the p-credit residue, one binary row
suffices for every receiver exponent. -/
theorem residual_coupon {p q a b S R H g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S) (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hR2:R.Coprime 2)
    (hPay:Den R∣G q (b+v q (G 2 S)+v q (sig R)+1)) (hRes:2^(S-1)∣sig R)
    (hH:0<H) (hHC:H.Coprime (p*q)) (hH2:H.Coprime 2) (hRH:R.Coprime H)
    (hHPay:Den H∣(G q (b+v q (G 2 S)+v q (sig R)+1)*sig R)/R)
    (hHQ:v q (sig H)=0) (hHP:¬g∣v p (sig H)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hF:0<G q (b+v q (G 2 S)+v q (sig R)+1):=Gpos _ _ (by omega)
  have hRHpay:Den (R*H)∣G q (b+v q (G 2 S)+v q (sig R)+1):=(append_iff hF hR hH hRH hPay).mpr hHPay
  have hSig:sig (R*H)=sig R*sig H:=sigmul hRH
  have hRQ:v q (sig (R*H))=v q (sig R):=by rw [hSig,v_mul (sig_pos hR) (sig_pos hH),hHQ,add_zero]
  have hRP:v p (sig (R*H))=v p (sig R)+v p (sig H):=by rw [hSig,v_mul (sig_pos hR) (sig_pos hH)]
  have hDiff:v p (sig R)%g≠v p (sig (R*H))%g:=by
    intro h
    rw [hRP] at h
    have he:Nat.ModEq g (v p (sig R)+0) (v p (sig R)+v p (sig H)):=by simpa [Nat.ModEq] using h
    exact hHP (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (v p (sig R)) he).symm)
  exact choice_paid hp hq hpq hp3 ha hb hS hg hGate hR (Nat.mul_pos hR hH)
    hRC (hRC.mul_left hHC) hR2 (hR2.mul_left hH2) hPay hRHpay rfl hRQ hRes
    (by rw [hSig];exact dvd_mul_of_dvd_left hRes _) hDiff

/-- One residual odd prime power can steer the receiver without any
additional binary reserve. Two return lengths d,dp have consecutive
p-credits. If both are q-quiet, one changes the receiver gate. -/
theorem powered_coupon {p q a b S R r d g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S) (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hR2:R.Coprime 2)
    (hPay:Den R∣G q (b+v q (G 2 S)+v q (sig R)+1)) (hRes:2^(S-1)∣sig R)
    (hr:r.Prime) (hr2:r≠2) (hrp:r≠p) (hrq:r≠q) (hrR:R.Coprime r)
    (hd:0<d) (hP:p∣G r d) (hQ:¬q∣G r (d*p))
    (hrPay:r^(d*p-1)∣(G q (b+v q (G 2 S)+v q (sig R)+1)*sig R)/R):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let Z:=G q (b+v q (G 2 S)+v q (sig R)+1)*sig R/R
  have hF:0<G q (b+v q (G 2 S)+v q (sig R)+1):=Gpos _ _ (by omega)
  have hRpaid: R∣G q (b+v q (G 2 S)+v q (sig R)+1)*sig R:=(paid_iff hR hF).mp hPay
  have hZeq:Z*R=G q (b+v q (G 2 S)+v q (sig R)+1)*sig R:=Nat.div_mul_cancel hRpaid
  have hZ:0<Z:=by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h,zero_mul] at hZeq
    exact (Nat.mul_pos hF (sig_pos hR)).ne' hZeq.symm
  have hDP:0<d*p:=Nat.mul_pos hd hp.pos
  have hStep:v p (G r (d*p))=v p (G r d)+1:=by
    have hh:=UniformOddTowerSize.carry_active hp (by omega) hr.one_lt hd hDP hP (dvd_mul_right d p)
    rwa [Nat.mul_div_cancel_left _ hd,show v p p=1 from hp.factorization_self] at hh
  have hQ0:¬q∣G r d:=fun h=>hQ (period_funding h)
  have hChoice:∃e:ℕ,0<e∧e≤d*p∧¬g∣v p (G r e)∧¬q∣G r e:=by
    by_cases h:g∣v p (G r d)
    · refine ⟨d*p,hDP,le_rfl,?_,hQ⟩
      intro h'
      rw [hStep] at h'
      have h1:=Nat.dvd_sub h' h
      rw [Nat.add_sub_cancel_left] at h1
      exact (Nat.not_dvd_of_pos_of_lt (by decide :0<1) (by omega)) h1
    · exact ⟨d,hd,Nat.le_mul_of_pos_right _ hp.pos,h,hQ0⟩
  obtain ⟨e,he,hE,hPE,hQE⟩:=hChoice
  let H:=r^(e-1)
  have hH:0<H:=pow_pos hr.pos _
  have hHC:H.Coprime (p*q):=(RootPairCoupon.root_coprime hp hq hr hrp hrq).pow_left _
  have hH2:H.Coprime 2:=((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_left _
  have hRH:R.Coprime H:=hrR.pow_right _
  have hHpay:H∣Z:=(pow_dvd_pow _ (by omega :e-1≤d*p-1)).trans hrPay
  have hDebt:Den H∣Z:=(paid_iff hH hZ).mpr (dvd_mul_of_dvd_left hHpay _)
  have hSig:sig H=G r e:=by unfold H;rw [gpow hr,show e-1+1=e by omega]
  exact residual_coupon hp hq hpq hp3 ha hb hS hg hGate hR hRC hR2 hPay hRes
    hH hHC hH2 hRH hDebt (by rw [hSig];exact Nat.factorization_eq_zero_of_not_dvd hQE) (by rwa [hSig])

#print axioms powered_coupon
#print axioms paid_iff
#print axioms append_iff
#print axioms residual_coupon
end ResidualPoweredCoupon
