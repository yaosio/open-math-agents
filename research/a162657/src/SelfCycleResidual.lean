import FourCycle17101
namespace SelfCycleResidual
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 10000000

/-- Two-source exact residual criterion for a self-return cycle. The
odd bank may include arbitrary powered descendants or internally cyclic
blocks. Binary debt is paid by the exact residual of BOTH target rows,
not separately by original roots. The receiver shift is charged exactly. -/
theorem self_binary_close {p q a b L T R:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hT:0<T) (hR:0<R) (hRC:R.Coprime (p*q)) (hOdd:R.Coprime 2)
    (hL:L=a+v p (G q (b+1))+v p (sig R)+v p (G 2 T)+1)
    (hQuiet:¬q∣G p L) (hRQ:v q (sig R)=0) (hBQ:v q (G 2 T)=0)
    (hPay:Den R∣G p L*G q (b+1))
    (hRes:2^(T-1)∣((G p L*G q (b+1))*sig R)/R):
    ∃m:ℕ,0<m∧Den m=p^a*q^b := by
  let F:=G p L*G q (b+1)
  let B:=2^(T-1)
  let H:=R*B
  let x:=L-1
  have hL0:0<L:=by omega
  have hX:x+1=L:=by unfold x;omega
  have hF:0<F:=Nat.mul_pos (Gpos _ _ hL0) (Gpos _ _ (by omega))
  have hB:0<B:=pow_pos (by decide) _
  have hHC:H.Coprime (p*q):=by
    have h2: (2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
    exact hRC.mul_left (h2.pow_left _)
  have hRB:R.Coprime B:=hOdd.pow_right _
  have hD:Den B∣F*sig R/R:=by unfold B;rw [OneCarrierDonor.den_prime_pow Nat.prime_two];exact hRes
  have hHP:Den H∣F:=(ResidualPoweredCoupon.append_iff hF hR hB hRB hPay).mpr hD
  have hSig:sig H=sig R*G 2 T:=by unfold H B;rw [sigmul hRB,gpow Nat.prime_two,show T-1+1=T by omega]
  have hVp:v p (sig H)=v p (sig R)+v p (G 2 T):=by rw [hSig,v_mul (sig_pos hR) (Gpos _ _ hT)]
  have hVq:v q (sig H)=0:=by rw [hSig,v_mul (sig_pos hR) (Gpos _ _ hT),hRQ,hBQ,zero_add]
  have hQ0:v q (G p L)=0:=Nat.factorization_eq_zero_of_not_dvd hQuiet
  have hH:0<H:=Nat.mul_pos hR hB
  refine ⟨p^x*q^b*H,Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH,?_⟩
  exact (PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr
    ⟨by rw [hVp];unfold x;omega,by rw [hX,hQ0,hVq];omega,by rwa [hX]⟩

/-- The four-cycle motif in general: a source-root r pays s, which
contributes binary reserve; the binary row pays the missing receiver
credit. These descendant roots may be far outside the original stock.
When all chosen odd roots are neutral, only binary credit determines
which self-source correction is needed. -/
theorem self_two_descendant {p q a b d T r s:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hT:0<T) (hr:r.Prime) (hs:s.Prime) (hr2:r≠2) (hs2:s≠2)
    (hrp:r≠p) (hrq:r≠q) (hsp:s≠p) (hsq:s≠q) (hrs:r≠s)
    (hFund:r∣G p d) (hChild:s∣r+1)
    (hPR:v p (r+1)=0) (hPS:v p (s+1)=0) (hQR:v q (r+1)=0) (hQS:v q (s+1)=0)
    (hQB:v q (G 2 T)=0) (hBinary:2^(T-1)∣(r+1)*(s+1))
    (hPeriod:d∣a+v p (G q (b+1))+v p (G 2 T)+1)
    (hQuiet:¬q∣G p (a+v p (G q (b+1))+v p (G 2 T)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b := by
  let L:=a+v p (G q (b+1))+v p (G 2 T)+1
  let F:=G p L*G q (b+1)
  let R:=r*s
  have hF:0<F:=Nat.mul_pos (Gpos _ _ (by dsimp [L];omega)) (Gpos _ _ (by omega))
  have hR:0<R:=Nat.mul_pos hr.pos hs.pos
  have hC:r.Coprime s:=(Nat.coprime_primes hr hs).mpr hrs
  have hSig:sig R=(r+1)*(s+1):=by unfold R;rw [sigmul hC,sigprime hr,sigprime hs]
  have hRC:R.Coprime (p*q):=(RootPairCoupon.root_coprime hp hq hr hrp hrq).mul_left (RootPairCoupon.root_coprime hp hq hs hsp hsq)
  have hR2:R.Coprime 2:=((Nat.coprime_primes hr Nat.prime_two).mpr hr2).mul_left ((Nat.coprime_primes hs Nat.prime_two).mpr hs2)
  have hL:G p d∣G p L:=by obtain ⟨k,hk⟩:=hPeriod;change L=d*k at hk;rw [hk];exact period_funding (dvd_refl _)
  have hrF:r∣F:=(hFund.trans hL).trans (dvd_mul_right _ _)
  have hDebt:R∣F*sig R:=by rw [hSig,←mul_assoc];exact (Nat.mul_dvd_mul hrF hChild).trans (dvd_mul_right _ _)
  have hPaid:Den R∣F:=(ResidualPoweredCoupon.paid_iff hR hF).mpr hDebt
  have hZ:(F*sig R/R)*R=F*sig R:=Nat.div_mul_cancel hDebt
  have hD:2^(T-1)∣F*sig R:=by rw [hSig];exact dvd_mul_of_dvd_right hBinary _
  have hRes:2^(T-1)∣F*sig R/R:=by
    rw [←hZ] at hD
    exact (hR2.symm.pow_left _).dvd_of_dvd_mul_right hD
  have hP:v p (sig R)=0:=by rw [hSig,v_mul (Nat.succ_pos r) (Nat.succ_pos s),hPR,hPS,zero_add]
  have hQ:v q (sig R)=0:=by rw [hSig,v_mul (Nat.succ_pos r) (Nat.succ_pos s),hQR,hQS,zero_add]
  exact self_binary_close hp hq hpq hp3 ha hb hT hR hRC hR2 (by rw [hP,add_zero]) hQuiet hQ hQB hPaid hRes

#print axioms self_binary_close
#print axioms self_two_descendant
end SelfCycleResidual
