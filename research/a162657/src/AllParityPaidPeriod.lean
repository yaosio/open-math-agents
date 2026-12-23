import RoughResidualCertificate
import PoweredOnlyContrast
namespace AllParityPaidPeriod
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000

/-- An arbitrary paid bank, INCLUDING binary factors, may steer the
receiver without changing the larger source exponent when its q-credit
is zero. Unlike separate binary-menu lemmas, this requires neither an
odd bank nor separately funded binary debt. -/
theorem paid_period {p q d g H:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (_hg:2≤g) (hGate:∀l,q∣G p l↔g∣l) (hH:0<H) (hHC:H.Coprime (p*q))
    (hPay:Den H∣G q d) (hQ:v q (sig H)=0) (hP:¬g∣v p (sig H)):
    ∀a b:ℕ,0<a→0<b→d∣b+1→∃m:ℕ,0<m∧Den m=p^a*q^b := by
  intro a b ha hb hd
  let X:=a+v p (G q (b+1))
  have hF:G q d∣G q (b+1):=by obtain ⟨k,hk⟩:=hd;rw [hk];exact period_funding (dvd_refl _)
  by_cases h: q∣G p (X+1)
  · let Y:=X+v p (sig H)
    have hQuiet:¬q∣G p (Y+1):=by
      intro hh
      have hx: g∣X+1:=(hGate _).mp h
      have hy: g∣Y+1:=(hGate _).mp hh
      have hDiff:=Nat.dvd_sub hy hx
      have he:Y+1-(X+1)=v p (sig H):=by unfold Y;omega
      rw [he] at hDiff
      exact hP hDiff
    have hV:v q (G p (Y+1))=0:=Nat.factorization_eq_zero_of_not_dvd hQuiet
    refine ⟨p^Y*q^b*H,Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH,?_⟩
    exact (PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr
      ⟨rfl,by omega,(hPay.trans hF).trans (dvd_mul_left _ _)⟩
  · have hV:v q (G p (X+1))=0:=Nat.factorization_eq_zero_of_not_dvd h
    have hSig:sig 1=1:=by simp [sig]
    have hp0:v p (sig 1)=0:=by rw [hSig];simp [v]
    have hq0:v q (sig 1)=0:=by rw [hSig];simp [v]
    refine ⟨p^X*q^b*1,Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) (by decide),?_⟩
    exact (PairFundedModes.funded_ledger hp hq hpq ha hb (by decide :0<1) (Nat.coprime_one_left _)).mpr
      ⟨by unfold X;omega,by omega,by simp [Den,sig]⟩

#print axioms paid_period
end AllParityPaidPeriod
