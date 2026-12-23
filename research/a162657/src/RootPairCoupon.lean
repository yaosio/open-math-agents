import ParityCoupon
namespace RootPairCoupon
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 10000000

/-- A self-unit paid at a+2 may also charge q. The collision is
harmless whenever its shifted q-row remains quiet. -/
theorem close {p q a b H d:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (ha:0<a) (hb:0<b) (hH:0<H) (hHC:H.Coprime (p*q))
    (hP:v p (sig H)=1) (hPay:Den H∣G p (a+2))
    (hGate:∀L,p∣G q L↔d∣L) (hQuiet:¬q∣G p (a+2))
    (hQ:¬d∣b+v q (sig H)+1):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let x:=a+1
  let y:=b+v q (sig H)
  have hPzero:v p (G q (y+1))=0:=Nat.factorization_eq_zero_of_not_dvd
    (fun h=>hQ ((hGate _).mp h))
  have hQzero:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd hQuiet
  have hm:0<p^x*q^y*H:=Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH
  refine ⟨p^x*q^y*H,hm,(PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr ⟨?_,?_,?_⟩⟩
  · rw [hPzero,hP,add_zero]
  · rw [hQzero,add_zero]
  · exact hPay.trans (dvd_mul_right _ _)

/-- Exact credit of a p/2 amplifier. -/
theorem amplifier_credit {p q T:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hT:0<T) (hTC:T.Coprime (p*q)) (hRatio:sig T*2=p*T):
    v p (sig T)=1∧v q (sig T)=0:=by
  have hpT:p.Coprime T:=(hTC.coprime_dvd_right (dvd_mul_right p q)).symm
  have hqT:q.Coprime T:=(hTC.coprime_dvd_right (dvd_mul_left q p)).symm
  have hzP:v p T=0:=Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hpT)
  have hzQ:v q T=0:=Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hqT)
  have h2P:v p 2=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide :0<2) (by omega))
  have h2Q:v q 2=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide :0<2) (by omega))
  have hqp:v q p=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hp.pos hpq)
  have h1:=congrArg (v p) hRatio
  rw [v_mul (sig_pos hT) (by decide :0<2),v_mul hp.pos hT,h2P,hzP,show v p p=1 from hp.factorization_self] at h1
  have h2:=congrArg (v q) hRatio
  rw [v_mul (sig_pos hT) (by decide :0<2),v_mul hp.pos hT,h2Q,hzQ,hqp] at h2
  omega

/-- An arbitrary p-neutral block paid by the self row can activate
a p/2 amplifier when its numerator is even. It is allowed to charge q. -/
theorem neutral_amplify {p q T R F:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hT:0<T) (hTC:T.Coprime (p*q)) (hRatio:sig T*2=p*T)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hRT:R.Coprime T)
    (hF:0<F) (hPay:R∣F) (hNeutral:v p (sig R)=0) (hEven:2∣sig R):
    0<R*T∧(R*T).Coprime (p*q)∧v p (sig (R*T))=1∧
      v q (sig (R*T))=v q (sig R)∧Den (R*T)∣F:=by
  obtain ⟨hVP,hVQ⟩:=amplifier_credit hp hq hpq hp3 hT hTC hRatio
  have hS:sig (R*T)=sig R*sig T:=sigmul hRT
  have hPaidT:T∣sig R*sig T:=by
    obtain ⟨z,hz⟩:=hEven
    rw [hz,show 2*z*sig T=z*(sig T*2) by ring,hRatio]
    exact dvd_mul_of_dvd_right (dvd_mul_left T p) z
  have hPaid:R*T∣F*sig (R*T):=by
    rw [hS]
    exact Nat.mul_dvd_mul hPay hPaidT
  refine ⟨Nat.mul_pos hR hT,hRC.mul_left hTC,?_ ,?_ ,UniformNeutralShift.debt_of_paid (Nat.mul_pos hR hT) hF hPaid⟩
  · rw [hS,v_mul (sig_pos hR) (sig_pos hT),hNeutral,hVP,zero_add]
  · rw [hS,v_mul (sig_pos hR) (sig_pos hT),hVQ,add_zero]

theorem root_coprime {p q r:ℕ} (hp:p.Prime) (hq:q.Prime) (hr:r.Prime)
    (hrp:r≠p) (hrq:r≠q):r.Coprime (p*q):=
  ((Nat.coprime_primes hr hp).mpr hrp).mul_right ((Nat.coprime_primes hr hq).mpr hrq)

theorem prime_even_sigma {r:ℕ} (hr:r.Prime) (hr2:r≠2):2∣sig r:=by
  rw [sigprime hr]
  have hh:=Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- If two distinct p-neutral odd roots are paid at the shifted source,
at least one of the three amplifier options r*T,s*T,r*s*T is a good
coupon. No q-neutrality requirement on the roots: if both single
q-shifts are bad, their sum is necessarily good. -/
theorem two_neutral_roots {p q a b T r s d:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hGate:∀L,p∣G q L↔d∣L)
    (hB:¬d∣b+1) (hQuiet:¬q∣G p (a+2))
    (hT:0<T) (hTC:T.Coprime (p*q)) (hRatio:sig T*2=p*T)
    (hr:r.Prime) (hs:s.Prime) (hrs:r≠s) (hr2:r≠2) (hs2:s≠2)
    (hrp:r≠p) (hsp:s≠p) (hrq:r≠q) (hsq:s≠q)
    (hrT:r.Coprime T) (hsT:s.Coprime T)
    (hrPay:r∣G p (a+2)) (hsPay:s∣G p (a+2))
    (hrN:v p (r+1)=0) (hsN:v p (s+1)=0):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hF:0<G p (a+2):=Gpos _ _ (by omega)
  have hrC:=root_coprime hp hq hr hrp hrq
  have hsC:=root_coprime hp hq hs hsp hsq
  have hrN':v p (sig r)=0:=by rwa [sigprime hr]
  have hsN':v p (sig s)=0:=by rwa [sigprime hs]
  let jr:=v q (sig r)
  let js:=v q (sig s)
  obtain ⟨hRT,hRTC,hRP,hRQ,hRD⟩:=neutral_amplify hp hq hpq hp3 hT hTC hRatio
    hr.pos hrC hrT hF hrPay hrN' (prime_even_sigma hr hr2)
  obtain ⟨hST,hSTC,hSP,hSQ,hSD⟩:=neutral_amplify hp hq hpq hp3 hT hTC hRatio
    hs.pos hsC hsT hF hsPay hsN' (prime_even_sigma hs hs2)
  by_cases hR:¬d∣b+jr+1
  · exact close hp hq hpq ha hb hRT hRTC hRP hRD hGate hQuiet (by simpa [jr,hRQ] using hR)
  by_cases hS:¬d∣b+js+1
  · exact close hp hq hpq ha hb hST hSTC hSP hSD hGate hQuiet (by simpa [js,hSQ] using hS)
  have hrB:d∣b+jr+1:=not_not.mp hR
  have hsB:d∣b+js+1:=not_not.mp hS
  have hPair:¬d∣b+(jr+js)+1:=by
    intro hh
    have hSum:=Nat.dvd_add hrB hsB
    have hDiff:=Nat.dvd_sub hSum hh
    have hE:(b+jr+1)+(b+js+1)-(b+(jr+js)+1)=b+1:=by omega
    rw [hE] at hDiff
    exact hB hDiff
  have hRS:0<r*s:=Nat.mul_pos hr.pos hs.pos
  have hRSC:r.Coprime s:=(Nat.coprime_primes hr hs).mpr hrs
  have hRSig:sig (r*s)=sig r*sig s:=sigmul hRSC
  have hRSN:v p (sig (r*s))=0:=by rw [hRSig,v_mul (sig_pos hr.pos) (sig_pos hs.pos),hrN',hsN',add_zero]
  have hRSQ:v q (sig (r*s))=jr+js:=by rw [hRSig,v_mul (sig_pos hr.pos) (sig_pos hs.pos)]
  have hRSPay:r*s∣G p (a+2):=hRSC.mul_dvd_of_dvd_of_dvd hrPay hsPay
  have hRSE:2∣sig (r*s):=by rw [hRSig];exact dvd_mul_of_dvd_left (prime_even_sigma hr hr2) _
  obtain ⟨hRST,hRSTC,hRSP,hRSQ',hRSD⟩:=neutral_amplify hp hq hpq hp3 hT hTC hRatio
    hRS (hrC.mul_left hsC) (hrT.mul_left hsT) hF hRSPay hRSN hRSE
  exact close hp hq hpq ha hb hRST hRSTC hRSP hRSD hGate hQuiet (by rwa [hRSQ',hRSQ])

/-- One neutral root plus one unit root also suffices. If both single
coupons have the forbidden q-shift, use their product without the
amplifier: p-charge stays exactly one. -/
theorem neutral_and_unit {p q a b T r s d:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hGate:∀L,p∣G q L↔d∣L)
    (hB:¬d∣b+1) (hQuiet:¬q∣G p (a+2))
    (hT:0<T) (hTC:T.Coprime (p*q)) (hRatio:sig T*2=p*T)
    (hr:r.Prime) (hs:s.Prime) (hrs:r≠s) (hr2:r≠2)
    (hrp:r≠p) (hsp:s≠p) (hrq:r≠q) (hsq:s≠q)
    (hrT:r.Coprime T)
    (hrPay:r∣G p (a+2)) (hsPay:s∣G p (a+2))
    (hrN:v p (r+1)=0) (hsU:v p (s+1)=1):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hF:0<G p (a+2):=Gpos _ _ (by omega)
  have hrC:=root_coprime hp hq hr hrp hrq
  have hsC:=root_coprime hp hq hs hsp hsq
  have hrN':v p (sig r)=0:=by rwa [sigprime hr]
  have hsU':v p (sig s)=1:=by rwa [sigprime hs]
  let jr:=v q (sig r)
  let js:=v q (sig s)
  obtain ⟨hRT,hRTC,hRP,hRQ,hRD⟩:=neutral_amplify hp hq hpq hp3 hT hTC hRatio
    hr.pos hrC hrT hF hrPay hrN' (prime_even_sigma hr hr2)
  have hsD:Den s∣G p (a+2):=UniformNeutralShift.debt_of_paid hs.pos hF
    (dvd_mul_of_dvd_left hsPay _)
  by_cases hR:¬d∣b+jr+1
  · exact close hp hq hpq ha hb hRT hRTC hRP hRD hGate hQuiet (by simpa [jr,hRQ] using hR)
  by_cases hS:¬d∣b+js+1
  · exact close hp hq hpq ha hb hs.pos hsC hsU' hsD hGate hQuiet hS
  have hrB:d∣b+jr+1:=not_not.mp hR
  have hsB:d∣b+js+1:=not_not.mp hS
  have hPair:¬d∣b+(jr+js)+1:=by
    intro hh
    have hDiff:=Nat.dvd_sub (Nat.dvd_add hrB hsB) hh
    have hE:(b+jr+1)+(b+js+1)-(b+(jr+js)+1)=b+1:=by omega
    rw [hE] at hDiff
    exact hB hDiff
  have hRS:0<r*s:=Nat.mul_pos hr.pos hs.pos
  have hRSC:r.Coprime s:=(Nat.coprime_primes hr hs).mpr hrs
  have hRSig:sig (r*s)=sig r*sig s:=sigmul hRSC
  have hRSU:v p (sig (r*s))=1:=by rw [hRSig,v_mul (sig_pos hr.pos) (sig_pos hs.pos),hrN',hsU',zero_add]
  have hRSQ:v q (sig (r*s))=jr+js:=by rw [hRSig,v_mul (sig_pos hr.pos) (sig_pos hs.pos)]
  have hRSPay:r*s∣G p (a+2):=hRSC.mul_dvd_of_dvd_of_dvd hrPay hsPay
  have hRSD:Den (r*s)∣G p (a+2):=UniformNeutralShift.debt_of_paid hRS hF (dvd_mul_of_dvd_left hRSPay _)
  exact close hp hq hpq ha hb hRS (hrC.mul_left hsC) hRSU hRSD hGate hQuiet (by rwa [hRSQ])
#print axioms close
#print axioms amplifier_credit
#print axioms neutral_amplify
#print axioms two_neutral_roots
#print axioms neutral_and_unit
end RootPairCoupon
