import RevisitHighCarryRepair
namespace RevisitForestRepair
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 12000000

/-- Arbitrary powered or squarefree source-funded bank, not
necessarily a divisor of the source itself. Pool binary credit
from the source and bank. The bank can credit the receiver
arbitrarily; only source-neutrality and the final receiver gate
are necessary. This removes the primitive-order assumptions
from the constructive interface. -/
theorem source_bank_repair {p q a b L R:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hne:p≠q) (hp3:3≤p) (hq3:3≤q)
    (ha:0<a) (hb:0<b) (hL:0<L)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hR2:R.Coprime 2)
    (hPaid:R∣G q (b+1)*sig R) (hBin:2^(L-1)∣G q (b+1)*sig R)
    (hQuiet:v q (sig R)=0) (hBinaryQuiet:¬q∣G 2 L)
    (hTargetQuiet:¬q∣G p (a+v p (G q (b+1))+v p (sig R)+v p (G 2 L)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let H:=2^(L-1)*R
  have hH:0<H:=Nat.mul_pos (pow_pos (by decide) _) hR
  have hSig:sig H=G 2 L*sig R:=by
    unfold H
    rw [sigmul (hR2.symm.pow_left _),gpow Nat.prime_two,show L-1+1=L by omega]
  have hHC:H.Coprime (p*q):=by
    have h2:(2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right
      ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
    exact (h2.pow_left _).mul_left hRC
  have hF:0<G q (b+1):=Gpos _ _ (by omega)
  have hPaidH:H∣G q (b+1)*sig R:=(hR2.symm.pow_left _).mul_dvd_of_dvd_of_dvd hBin hPaid
  have hPaid':H∣G q (b+1)*sig H:=by
    rw [hSig,show G q (b+1)*(G 2 L*sig R)=G 2 L*(G q (b+1)*sig R) by ring]
    exact hPaidH.trans (dvd_mul_left _ _)
  have hDebt:=UniformNeutralShift.debt_of_paid hH hF hPaid'
  have hVq:v q (sig H)=0:=by
    rw [hSig,v_mul (Gpos _ _ hL) (sig_pos hR),
      show v q (G 2 L)=0 from Nat.factorization_eq_zero_of_not_dvd hBinaryQuiet,hQuiet,add_zero]
  have hVp:v p (sig H)=v p (sig R)+v p (G 2 L):=by rw [hSig,v_mul (Gpos _ _ hL) (sig_pos hR),add_comm]
  let x:=a+v p (G q (b+1))+v p (sig R)+v p (G 2 L)
  have hQzero:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd hTargetQuiet
  have hm:0<p^x*q^b*H:=Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH
  refine ⟨p^x*q^b*H,hm,?_⟩
  rcases lt_or_gt_of_ne hne with hpq|hqp
  · exact (PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr
      ⟨by rw [hVp];unfold x;omega,by rw [hVq,hQzero,add_zero,add_zero],hDebt.trans (dvd_mul_left _ _)⟩
  · have hHC':H.Coprime (q*p):=by rwa [mul_comm]
    have hD':Den (q^b*p^x*H)=q^b*p^a:=(PairFundedModes.funded_ledger hq hp hqp hb ha hH hHC').mpr
      ⟨by rw [hVq,hQzero,add_zero,add_zero],by rw [hVp];unfold x;omega,hDebt.trans (dvd_mul_right _ _)⟩
    rwa [mul_comm (q^b) (p^x),mul_comm (q^b) (p^a)] at hD'

theorem alternate_base_repair {p q s a b L R:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hne:p≠q) (hs:s.Prime) (hsp:s≠p) (hsq:s≠q)
    (ha:0<a) (hb:0<b) (hL:0<L)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hRs:R.Coprime s)
    (hPaid:R∣G q (b+1)*sig R) (hBin:s^(L-1)∣G q (b+1)*sig R)
    (hQuiet:v q (sig R)=0) (hBaseQuiet:¬q∣G s L)
    (hTargetQuiet:¬q∣G p (a+v p (G q (b+1))+v p (sig R)+v p (G s L)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let H:=s^(L-1)*R
  have hH:0<H:=Nat.mul_pos (pow_pos hs.pos _) hR
  have hSig:sig H=G s L*sig R:=by
    unfold H
    rw [sigmul (hRs.symm.pow_left _),gpow hs,show L-1+1=L by omega]
  have hHC:H.Coprime (p*q):=by
    have h2:s.Coprime (p*q):=((Nat.coprime_primes hs hp).mpr hsp).mul_right
      ((Nat.coprime_primes hs hq).mpr hsq)
    exact (h2.pow_left _).mul_left hRC
  have hF:0<G q (b+1):=Gpos _ _ (by omega)
  have hPaidH:H∣G q (b+1)*sig R:=(hRs.symm.pow_left _).mul_dvd_of_dvd_of_dvd hBin hPaid
  have hPaid':H∣G q (b+1)*sig H:=by
    rw [hSig,show G q (b+1)*(G s L*sig R)=G s L*(G q (b+1)*sig R) by ring]
    exact hPaidH.trans (dvd_mul_left _ _)
  have hDebt:=UniformNeutralShift.debt_of_paid hH hF hPaid'
  have hVq:v q (sig H)=0:=by
    rw [hSig,v_mul (Gpos _ _ hL) (sig_pos hR),
      show v q (G s L)=0 from Nat.factorization_eq_zero_of_not_dvd hBaseQuiet,hQuiet,add_zero]
  have hVp:v p (sig H)=v p (sig R)+v p (G s L):=by rw [hSig,v_mul (Gpos _ _ hL) (sig_pos hR),add_comm]
  let x:=a+v p (G q (b+1))+v p (sig R)+v p (G s L)
  have hQzero:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd hTargetQuiet
  have hm:0<p^x*q^b*H:=Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH
  refine ⟨p^x*q^b*H,hm,?_⟩
  rcases lt_or_gt_of_ne hne with hpq|hqp
  · exact (PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr
      ⟨by rw [hVp];unfold x;omega,by rw [hVq,hQzero,add_zero,add_zero],hDebt.trans (dvd_mul_left _ _)⟩
  · have hHC':H.Coprime (q*p):=by rwa [mul_comm]
    have hD':Den (q^b*p^x*H)=q^b*p^a:=(PairFundedModes.funded_ledger hq hp hqp hb ha hH hHC').mpr
      ⟨by rw [hVq,hQzero,add_zero,add_zero],by rw [hVp];unfold x;omega,hDebt.trans (dvd_mul_right _ _)⟩
    rwa [mul_comm (q^b) (p^x),mul_comm (q^b) (p^a)] at hD'

/-- Source-neutral bank with enough pooled binary stock for
two adjacent quiet lengths steers every receiver exponent:
the receiver credit differs by one, so a gate ≥2 cannot
block both. This is a constructive uniform reducing claim. -/
theorem source_bank_all_receiver_exponents {p q b L R g:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hne:p≠q) (hp3:3≤p) (hq3:3≤q)
    (hb:0<b) (hL:0<L) (hGate:∀l:ℕ,q∣G p l↔g∣l) (hg:2≤g)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hR2:R.Coprime 2)
    (hPaid:R∣G q (b+1)*sig R) (hBin:2^(L*p-1)∣G q (b+1)*sig R)
    (hQuiet:v q (sig R)=0) (hBinaryQuiet:¬q∣G 2 L) (hBinaryQuiet':¬q∣G 2 (L*p)) (hReturn:p∣G 2 L):
    ∀a:ℕ,0<a→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  intro a ha
  let M:=a+v p (G q (b+1))+v p (sig R)
  have hStep:=UniversalBinaryShift.p_step hp hp3 hL hReturn
  by_cases hh:g∣M+v p (G 2 L)+1
  · have hQuiet':¬q∣G p (M+v p (G 2 (L*p))+1):=by
      intro h
      have hD:=(hGate _).mp h
      rw [hStep] at hD
      have hSub:=Nat.dvd_sub hD hh
      rw [show M+(v p (G 2 L)+1)+1-(M+v p (G 2 L)+1)=1 by omega] at hSub
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hSub
    exact source_bank_repair hp hq hne hp3 hq3 ha hb (Nat.mul_pos hL hp.pos) hR hRC hR2 hPaid hBin hQuiet hBinaryQuiet' hQuiet'
  · have hQuiet':¬q∣G p (M+v p (G 2 L)+1):=fun h=>hh ((hGate _).mp h)
    have hLe:L≤L*p:=Nat.le_mul_of_pos_right _ hp.pos
    exact source_bank_repair hp hq hne hp3 hq3 ha hb hL hR hRC hR2 hPaid ((pow_dvd_pow 2 (by omega)).trans hBin) hQuiet hBinaryQuiet hQuiet'

#print axioms source_bank_repair
#print axioms alternate_base_repair
#print axioms source_bank_all_receiver_exponents
end RevisitForestRepair
