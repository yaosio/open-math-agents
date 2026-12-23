import MixedPrimeWalk
import FeedbackCoreBound
namespace AllPrimeAcyclicBound
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid FinitePoweredPath MixedPoweredPathBound MixedPrimeWalk
set_option maxHeartbeats 10000000

/-- Source-removal ordering for any prime-power bank, including 2. -/
inductive Bank : ℕ→Prop
  | empty : Bank 1
  | first {r e H:ℕ} (hr:r.Prime) (he:0<e) (hH:Bank H)
      (hC:H.Coprime r) (hQuiet:(sig H).Coprime r) : Bank (r^e*H)

theorem bank_pos {H} (hB:Bank H):0<H:=by
  induction hB with
  | empty => decide
  | first hr he hH hC hQuiet ih => exact Nat.mul_pos (pow_pos hr.pos _) ih

theorem append_prime {F S B R Z N r e Z'} (hP:MixedPrimeWalk.Walk F S B R Z N) (hr:r.Prime)
    (hRC:R.Coprime r) (he:0<e) (hPay:r^e∣Z) (hNext:Z'*r^e=Z*G r (e+1)):
    ∃ S' B',MixedPrimeWalk.Walk F S' B' (R*r^e) Z' (N+1):=by
  rcases hr.eq_two_or_odd with rfl|ho
  · have hb:B=false:=by
      cases B
      · rfl
      · have hd:=Nat.dvd_gcd ((MixedPrimeWalk.used_dvd hP).2 rfl) (dvd_refl 2)
        rw [hRC.gcd_eq_one] at hd
        exact False.elim (Nat.prime_two.not_dvd_one hd)
    subst B
    exact ⟨S,true,MixedPrimeWalk.Walk.even hP hRC he hPay hNext⟩
  · let k:ℕ:=(r-3)/2
    have hr2:2≤r:=hr.two_le
    have hBase:base k=r:=by unfold base k;omega
    have hk:k∉S:=by
      intro hmem
      have hd: r∣R:=by rw [←hBase];exact (MixedPrimeWalk.used_dvd hP).1 k hmem
      have hh:=Nat.dvd_gcd hd (dvd_refl r)
      rw [hRC.gcd_eq_one] at hh
      exact hr.not_dvd_one hh
    have hStep:MixedPrimeWalk.Walk F (insert k S) B (R*(base k)^e) Z' (N+1):=MixedPrimeWalk.Walk.odd hP hk
      (hBase.symm ▸ hr) (by rwa [hBase]) he (by rwa [hBase]) (by rwa [hBase])
    exact ⟨insert k S,B,by simpa [hBase] using hStep⟩

theorem extend_ordered {F H:ℕ} (hF:0<F) (hB:Bank H):
    ∀ {S:Finset ℕ} {B:Bool} {R Z N:ℕ}, MixedPrimeWalk.Walk F S B R Z N → R.Coprime H → Den H∣Z →
      ∃S' B' Z' N',MixedPrimeWalk.Walk F S' B' (R*H) Z' N' := by
  induction hB with
  | empty =>
    intro S B R Z N hP hRC hPay
    exact ⟨S,B,Z,N,by simpa using hP⟩
  | @first r e H hr he hH hC hQuiet ih =>
    intro S B R Z N hP hRC hPay
    have hZ:0<Z:=(MixedPoweredPathBound.invariants hF (abstract_path hP)).1
    have hHpos:=bank_pos hH
    have hBaseD:r∣r^e:=dvd_pow_self _ (by omega)
    have hRCp:R.Coprime r:=hRC.of_dvd_right (hBaseD.trans (dvd_mul_right _ _))
    have hFund:=AcyclicPoweredBank.first_paid hZ hr hHpos hC hQuiet hPay
    let Z' := Z*G r (e+1)/r^e
    have hD:r^e∣Z*G r (e+1):=dvd_mul_of_dvd_left hFund _
    have hNext:Z'*r^e=Z*G r (e+1):=Nat.div_mul_cancel hD
    obtain ⟨S',B',hStep⟩:=append_prime hP hr hRCp he hFund hNext
    have hp:0<r^e:=pow_pos hr.pos _
    have hDen:Den (r^e)∣Z:=by rwa [OneCarrierDonor.den_prime_pow hr]
    have hTail:Den H∣Z' := by
      have hh:=(ResidualPoweredCoupon.append_iff hZ hp hHpos (hC.symm.pow_left _) hDen).mp hPay
      simpa [Z',gpow hr] using hh
    have hRtail:R.Coprime H:=hRC.of_dvd_right (dvd_mul_left _ _)
    obtain ⟨S'',B'',Z'',N'',hFinal⟩:=ih hStep (hRtail.mul_left (hC.symm.pow_left _)) hTail
    exact ⟨S'',B'',Z'',N'',by simpa [mul_assoc] using hFinal⟩

/-- For every paid acyclic bank, with arbitrary prime powers and no
restrictions on parity, the entire bank divides (4F²)!. -/
theorem complete {F H:ℕ} (hF:0<F) (hB:Bank H) (hPay:Den H∣F):H∣(4*F^2).factorial := by
  obtain ⟨S,B,Z,N,hP⟩:=extend_ordered hF hB (MixedPrimeWalk.Walk.start (F:=F)) (Nat.coprime_one_left H) hPay
  simp only [one_mul] at hP
  exact factorial_bound hF hP

/-- Even and odd arbitrary powered complement of a fixed feedback core.
No independent payment of K is assumed. -/
theorem feedback_complement {F K H:ℕ} (hF:0<F) (hK:0<K) (hC:K.Coprime H)
    (hB:Bank H) (hPay:Den (K*H)∣F):H∣(4*(F*sig K)^2).factorial :=
  complete (Nat.mul_pos hF (sig_pos hK)) hB (FeedbackCoreBound.acyclic_complement_paid hF hK (bank_pos hB) hC hPay)

#print axioms complete
#print axioms feedback_complement
end AllPrimeAcyclicBound
