import BoundedPaidPrimeWalk
namespace AcyclicPoweredBank
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid FinitePoweredPath BoundedPaidPrimeWalk
set_option maxHeartbeats 9000000

/-- Topologically ordered prime powers: each first prime is absent from
the remaining factors and from their entire numerator. This is exactly
the source-removal ordering of an acyclic auxiliary credit graph. -/
inductive Bank : ℕ→Prop
  | empty : Bank 1
  | first {k e H:ℕ} (hr:(base k).Prime) (he:0<e) (hH:Bank H)
      (hC:H.Coprime (base k)) (hQuiet:(sig H).Coprime (base k)) : Bank ((base k)^e*H)

theorem bank_pos {H} (hB:Bank H):0<H := by
  induction hB with
  | empty => decide
  | first hr he hH hC hQuiet ih => exact Nat.mul_pos (pow_pos hr.pos _) ih

theorem used_dvd {F S R Z N} (hP:PrimePath F S R Z N):∀ k∈S,base k∣R := by
  induction hP with
  | start => simp
  | @extend S R Z N k e Z' hP hk hr hRC he hPay hNext ih =>
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    · exact dvd_mul_of_dvd_left (ih j hj) _

/-- The first source of an acyclic bank cannot be financed by any later
prime power. If the whole bank is paid, its full prime-power cost must
already divide the external stock. -/
theorem first_paid {F r e H:ℕ} (hF:0<F) (hr:r.Prime) (hH:0<H)
    (hC:H.Coprime r) (hQuiet:(sig H).Coprime r) (hPay:Den (r^e*H)∣F):r^e∣F := by
  have hRC:(r^e).Coprime H:=hC.symm.pow_left _
  have hD: r^e*H∣F*sig (r^e*H):=(ResidualPoweredCoupon.paid_iff (Nat.mul_pos (pow_pos hr.pos _) hH) hF).mp hPay
  rw [sigmul hRC,gpow hr] at hD
  have hPow : r^e∣F*(G r (e+1)*sig H):=(dvd_mul_right _ _).trans hD
  have hOwn:r.Coprime (G r (e+1)):=hr.coprime_iff_not_dvd.mpr (own_not_dvd hr.one_lt (by omega))
  exact ((hOwn.mul_right hQuiet.symm).pow_left _).dvd_of_dvd_mul_right hPow

/-- Any paid topologically ordered bank can be processed by successive
fully funded prime-power steps from the exact residual. -/
-- Actual quantified statement below, with S a finite set.
theorem extend_ordered {F H:ℕ} (hF:0<F) (hB:Bank H) :
    ∀ {S:Finset ℕ} {R Z N:ℕ}, PrimePath F S R Z N → R.Coprime H → Den H∣Z →
      ∃S' Z' N',PrimePath F S' (R*H) Z' N' := by
  induction hB with
  | empty =>
    intro S R Z N hP hRC hPay
    exact ⟨S,Z,N,by simpa using hP⟩
  | @first k e H hr he hH hC hQuiet ih =>
    intro S R Z N hP hRC hPay
    have hZ:0<Z:=(FinitePoweredPath.invariants hF (to_abstract hP)).1
    have hHpos:=bank_pos hH
    have hBaseD:base k∣(base k)^e:=dvd_pow_self _ (by omega)
    have hRCp:R.Coprime (base k):=hRC.of_dvd_right (hBaseD.trans (dvd_mul_right _ _))
    have hk:k∉S:=by
      intro hm
      have hd:=Nat.dvd_gcd (used_dvd hP k hm) (dvd_refl (base k))
      rw [hRCp.gcd_eq_one] at hd
      exact hr.not_dvd_one hd
    have hFund:=first_paid hZ hr hHpos hC hQuiet hPay
    let Z' := Z*G (base k) (e+1)/(base k)^e
    have hD: (base k)^e∣Z*G (base k) (e+1):=dvd_mul_of_dvd_left hFund _
    have hNext:Z'*(base k)^e=Z*G (base k) (e+1):=Nat.div_mul_cancel hD
    have hStep:=PrimePath.extend hP hk hr hRCp he hFund hNext
    have hp:0<(base k)^e:=pow_pos hr.pos _
    have hDen:Den ((base k)^e)∣Z:=by rwa [OneCarrierDonor.den_prime_pow hr]
    have hTail:Den H∣Z' := by
      have hh:=(ResidualPoweredCoupon.append_iff hZ hp hHpos (hC.symm.pow_left _) hDen).mp hPay
      simpa [Z',gpow hr] using hh
    have hRtail:R.Coprime H:=hRC.of_dvd_right (dvd_mul_left _ _)
    obtain ⟨S'',Z'',N'',hFinal⟩:=ih hStep (hRtail.mul_left (hC.symm.pow_left _)) hTail
    exact ⟨S'',Z'',N'',by simpa [mul_assoc] using hFinal⟩

/-- No acyclic, arbitrary powered odd bank paid by fixed F needs a
cutoff search. It is itself a bounded prime walk. -/
theorem complete {F H:ℕ} (hF:0<F) (hB:Bank H) (hPay:Den H∣F):
    ∃S Z N,PrimePath F S H Z N ∧ Z≤F^2 ∧ H≤(F^2)^(F^2-F) := by
  obtain ⟨S,Z,N,hP⟩:=extend_ordered hF hB (PrimePath.start (F:=F)) (Nat.coprime_one_left H) hPay
  simp only [one_mul] at hP
  have hBounds:=BoundedPaidPrimeWalk.bounds hF hP
  exact ⟨S,Z,N,hP,hBounds.2.2.2.1,hBounds.2.2.2.2.2⟩

#print axioms first_paid
#print axioms extend_ordered
#print axioms complete
end AcyclicPoweredBank
