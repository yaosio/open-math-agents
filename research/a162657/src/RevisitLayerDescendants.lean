import RevisitUniversalLayer
namespace RevisitLayerDescendants
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 16000000

/-- Any paid, source-neutral bank with exact receiver credit
realizes the two-prime target if the receiver's shifted row
does not charge the source. -/
theorem final_source_bank {p q a b H:ℕ} (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (ha:0<a) (hb:0<b) (hH:0<H) (hHC:H.Coprime (p*q))
    (hPay:H∣G q (b+1)*sig H) (hQuiet:v q (sig H)=0)
    (hTargetQuiet:¬q∣G p (a+v p (G q (b+1))+v p (sig H)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let x:=a+v p (G q (b+1))+v p (sig H)
  have hF:0<G q (b+1):=Gpos _ _ (by omega)
  have hDebt:=UniformNeutralShift.debt_of_paid hH hF hPay
  have hQzero:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd hTargetQuiet
  have hm:0<p^x*q^b*H:=Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH
  refine ⟨p^x*q^b*H,hm,?_⟩
  rcases lt_or_gt_of_ne hne with hpq|hqp
  · exact (PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr
      ⟨by unfold x;omega,by rw [hQuiet,hQzero,add_zero,add_zero],hDebt.trans (dvd_mul_left _ _)⟩
  · have hHC':H.Coprime (q*p):=by rwa [mul_comm]
    have hD':Den (q^b*p^x*H)=q^b*p^a:=(PairFundedModes.funded_ledger hq hp hqp hb ha hH hHC').mpr
      ⟨by rw [hQuiet,hQzero,add_zero,add_zero],by unfold x;omega,hDebt.trans (dvd_mul_right _ _)⟩
    rwa [mul_comm (q^b) (p^x),mul_comm (q^b) (p^a)] at hD'

/-- Descendants may be financed after the binary row rather
than requiring the bank to be funded before it. Descendant binary credit
may itself fund the binary row, allowing genuine cycles. This breaks
the equal-binary-return obstruction. -/
theorem binary_descendants {p q a b L H T:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hne:p≠q) (hp3:3≤p) (hq3:3≤q) (ha:0<a) (hb:0<b) (hL:0<L)
    (hH:0<H) (hT:0<T) (hHC:H.Coprime (p*q)) (hTC:T.Coprime (p*q))
    (hH2:H.Coprime 2) (hT2:T.Coprime 2) (hHT:H.Coprime T)
    (hPay:H∣G q (b+1)*sig H) (hBin:2^(L-1)∣G q (b+1)*sig H*sig T)
    (hTPay:T∣G 2 L*sig H*sig T) (hQuiet:v q (sig H)=0) (hTQuiet:v q (sig T)=0)
    (hBinaryQuiet:¬q∣G 2 L)
    (hTargetQuiet:¬q∣G p (a+v p (G q (b+1))+v p (sig H)+v p (G 2 L)+v p (sig T)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let B:=2^(L-1)*H
  let R:=B*T
  have hB:0<B:=Nat.mul_pos (pow_pos (by decide) _) hH
  have hR:0<R:=Nat.mul_pos hB hT
  have hBC:B.Coprime (p*q):=by
    have hc:(2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
    exact (hc.pow_left _).mul_left hHC
  have hBT:B.Coprime T:=(hT2.symm.pow_left _).mul_left hHT
  have hSigB:sig B=G 2 L*sig H:=by unfold B;rw [sigmul (hH2.symm.pow_left _),gpow Nat.prime_two,show L-1+1=L by omega]
  have hSigR:sig R=G 2 L*sig H*sig T:=by unfold R;rw [sigmul hBT,hSigB]
  have hPaidB:B∣G q (b+1)*sig H*sig T:=(hH2.symm.pow_left _).mul_dvd_of_dvd_of_dvd hBin (hPay.trans (dvd_mul_right _ _))
  have hPaidB':B∣G q (b+1)*sig R:=by
    rw [hSigR,show G q (b+1)*(G 2 L*sig H*sig T)=(G q (b+1)*sig H*sig T)*G 2 L by ring]
    exact hPaidB.trans (dvd_mul_right _ _)
  have hPaidT:T∣G q (b+1)*sig R:=by rw [hSigR];exact hTPay.trans (dvd_mul_left _ _)
  have hPaid:R∣G q (b+1)*sig R:=hBT.mul_dvd_of_dvd_of_dvd hPaidB' hPaidT
  have hVq:v q (sig R)=0:=by
    rw [hSigR,v_mul (Nat.mul_pos (Gpos _ _ hL) (sig_pos hH)) (sig_pos hT),
      v_mul (Gpos _ _ hL) (sig_pos hH),show v q (G 2 L)=0 from Nat.factorization_eq_zero_of_not_dvd hBinaryQuiet,hQuiet,hTQuiet]
  have hVp:v p (sig R)=v p (sig H)+v p (G 2 L)+v p (sig T):=by
    rw [hSigR,v_mul (Nat.mul_pos (Gpos _ _ hL) (sig_pos hH)) (sig_pos hT),v_mul (Gpos _ _ hL) (sig_pos hH),add_comm (v p (G 2 L))]
  exact final_source_bank hp hq hne ha hb hR (hBC.mul_left hTC) hPaid hVq (by simpa [hVp,add_assoc] using hTargetQuiet)

#print axioms final_source_bank
#print axioms binary_descendants
end RevisitLayerDescendants

namespace RevisitLayerDescendants
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid

/-- Disjoint primitive layers augment a mutually financed low
bank and powered binary/descendant block. No giant factors need
be explicitly identified. -/
theorem pooled_cyclic_descendants {p q a b D I E L H T:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hne:p≠q) (hp3:3≤p) (hq3:3≤q)
    (ha:0<a) (hb:0<b) (hD:0<D) (hL:0<L)
    (hAct:(q:ZMod p)^D=1) (hSign:(p:ZMod q)≠1∧(p:ZMod q)≠ -1)
    (hLayer:D*p^(I+E)∣b+1)
    (hH:0<H) (hT:0<T) (hHC:H.Coprime (p*q)) (hTC:T.Coprime (p*q))
    (hH2:H.Coprime 2) (hT2:T.Coprime 2) (hHT:H.Coprime T)
    (hBound:∀s:ℕ,s.Prime→s∣H*T→s≤p^(I+1))
    (hPay:H∣G q (b+1)*sig H) (hTPay:T∣G 2 L*sig H*sig T)
    (hQuiet:v q (sig H)=0) (hTQuiet:v q (sig T)=0)
    (hBudget:L-1≤E+v 2 (G q (b+1))+v 2 (sig H)+v 2 (sig T))
    (hBinaryQuiet:¬q∣G 2 L)
    (hTargetQuiet:¬q∣G p (a+v p (G q (b+1))+v p (sig H)+v p (G 2 L)+v p (sig T)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨R,hR,hRC,hR2,hRP,hRV,hRQ,hR2pay,hC⟩:=RevisitUniversalLayer.layer_bank_from hp hq hp3 hD hAct hSign
    (by omega:0<b+1) hLayer hBound
  have hRH:R.Coprime H:=hC.of_dvd_right (dvd_mul_right _ _)
  have hRT:R.Coprime T:=hC.of_dvd_right (dvd_mul_left _ _)
  have hSig:sig (R*H)=sig R*sig H:=sigmul hRH
  have hRHpos:0<R*H:=Nat.mul_pos hR hH
  have hF:0<G q (b+1):=Gpos _ _ (by omega)
  have hPaid:R*H∣G q (b+1)*sig (R*H):=by
    rw [hSig]
    have h1:R∣G q (b+1)*sig H:=dvd_mul_of_dvd_left hRP _
    have h2:=hRH.mul_dvd_of_dvd_of_dvd h1 hPay
    exact h2.trans (by rw [show G q (b+1)*(sig R*sig H)=(G q (b+1)*sig H)*sig R by ring];exact dvd_mul_right _ _)
  have hTpay':T∣G 2 L*sig (R*H)*sig T:=by
    rw [hSig,show G 2 L*(sig R*sig H)*sig T=(G 2 L*sig H*sig T)*sig R by ring]
    exact hTPay.trans (dvd_mul_right _ _)
  have hBin:2^(L-1)∣G q (b+1)*sig (R*H)*sig T:=by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_pos (Nat.mul_pos hF (sig_pos hRHpos)) (sig_pos hT)).ne').mpr
    change L-1≤v 2 (G q (b+1)*sig (R*H)*sig T)
    rw [v_mul (Nat.mul_pos hF (sig_pos hRHpos)) (sig_pos hT),hSig,v_mul hF (Nat.mul_pos (sig_pos hR) (sig_pos hH)),v_mul (sig_pos hR) (sig_pos hH)]
    have hk:E≤v 2 (sig R):=(Nat.prime_two.pow_dvd_iff_le_factorization (sig_pos hR).ne').mp hR2pay
    omega
  have hQ:v q (sig (R*H))=0:=by rw [hSig,v_mul (sig_pos hR) (sig_pos hH),hRQ,hQuiet]
  have hP:v p (sig (R*H))=v p (sig H):=by rw [hSig,v_mul (sig_pos hR) (sig_pos hH),hRV,zero_add]
  exact binary_descendants hp hq hne hp3 hq3 ha hb hL hRHpos hT (hRC.mul_left hHC) hTC
    (hR2.mul_left hH2) hT2 (hRT.mul_left hHT) hPaid hBin hTpay' hQ hTQuiet hBinaryQuiet (by simpa [hP] using hTargetQuiet)

#print axioms pooled_cyclic_descendants
end RevisitLayerDescendants

namespace RevisitLayerDescendants
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid

/-- General cyclic bank: allow arbitrary powered odd helpers
and simultaneous funding by the binary numerator. Augment the
binary stock by disjoint high layers, whose existence is proved
arithmetically. No restriction on internal funding topology. -/
theorem universal_cyclic_bank {p q a b D I E L H:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hne:p≠q) (hp3:3≤p) (hq3:3≤q)
    (ha:0<a) (hb:0<b) (hD:0<D) (hL:0<L)
    (hAct:(q:ZMod p)^D=1) (hSign:(p:ZMod q)≠1∧(p:ZMod q)≠ -1)
    (hLayer:D*p^(I+E)∣b+1)
    (hH:0<H) (hHC:H.Coprime (p*q)) (hH2:H.Coprime 2)
    (hBound:∀s:ℕ,s.Prime→s∣H→s≤p^(I+1))
    (hPay:H∣G q (b+1)*sig H*G 2 L) (hQuiet:v q (sig H)=0)
    (hBudget:L-1≤E+v 2 (G q (b+1))+v 2 (sig H))
    (hBinaryQuiet:¬q∣G 2 L)
    (hTargetQuiet:¬q∣G p (a+v p (G q (b+1))+v p (sig H)+v p (G 2 L)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨R,hR,hRC,hR2,hRP,hRV,hRQ,hR2pay,hC⟩:=RevisitUniversalLayer.layer_bank_from hp hq hp3 hD hAct hSign
    (by omega:0<b+1) hLayer hBound
  let V:=2^(L-1)*(R*H)
  have hV:0<V:=Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos hR hH)
  have hVodd:(R*H).Coprime 2:=hR2.mul_left hH2
  have hVC:V.Coprime (p*q):=by
    have hc:(2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
    exact (hc.pow_left _).mul_left (hRC.mul_left hHC)
  have hSig:sig V=G 2 L*(sig R*sig H):=by
    unfold V
    rw [sigmul (hVodd.symm.pow_left _),sigmul hC,gpow Nat.prime_two,show L-1+1=L by omega]
  have hF:0<G q (b+1):=Gpos _ _ (by omega)
  have hPaid:R*H∣G q (b+1)*sig V:=by
    rw [hSig]
    have h1:R∣G q (b+1)*sig H*G 2 L:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hRP _) _
    have h2:=hC.mul_dvd_of_dvd_of_dvd h1 hPay
    exact h2.trans (by rw [show G q (b+1)*(G 2 L*(sig R*sig H))=(G q (b+1)*sig H*G 2 L)*sig R by ring];exact dvd_mul_right _ _)
  have hBin:2^(L-1)∣G q (b+1)*sig V:=by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_pos hF (sig_pos hV)).ne').mpr
    change L-1≤v 2 (G q (b+1)*sig V)
    rw [hSig,v_mul hF (Nat.mul_pos (Gpos _ _ hL) (Nat.mul_pos (sig_pos hR) (sig_pos hH))),
      v_mul (Gpos _ _ hL) (Nat.mul_pos (sig_pos hR) (sig_pos hH)),v_mul (sig_pos hR) (sig_pos hH)]
    have hk:E≤v 2 (sig R):=(Nat.prime_two.pow_dvd_iff_le_factorization (sig_pos hR).ne').mp hR2pay
    omega
  have hPayV:V∣G q (b+1)*sig V:=(hVodd.symm.pow_left _).mul_dvd_of_dvd_of_dvd hBin hPaid
  have hQ:v q (sig V)=0:=by
    rw [hSig,v_mul (Gpos _ _ hL) (Nat.mul_pos (sig_pos hR) (sig_pos hH)),v_mul (sig_pos hR) (sig_pos hH),
      hRQ,hQuiet,show v q (G 2 L)=0 from Nat.factorization_eq_zero_of_not_dvd hBinaryQuiet]
  have hP:v p (sig V)=v p (sig H)+v p (G 2 L):=by
    rw [hSig,v_mul (Gpos _ _ hL) (Nat.mul_pos (sig_pos hR) (sig_pos hH)),v_mul (sig_pos hR) (sig_pos hH),hRV,zero_add,add_comm]
  exact final_source_bank hp hq hne ha hb hV hVC hPayV hQ (by simpa [hP,add_assoc] using hTargetQuiet)

#print axioms universal_cyclic_bank
end RevisitLayerDescendants
