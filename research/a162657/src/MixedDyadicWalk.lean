import DescendantExamples
namespace MixedDyadicWalk
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 8000000

theorem residual_v2 {F R:ℕ} (hF:0<F) (hR:0<R) (hR2:R.Coprime 2) (hPay:Den R∣F):
    v 2 (F*sig R/R)=v 2 F+v 2 (sig R):=by
  have hPaid: R∣F*sig R:=(ResidualPoweredCoupon.paid_iff hR hF).mp hPay
  let Z:=F*sig R/R
  have hZeq:Z*R=F*sig R:=Nat.div_mul_cancel hPaid
  have hZ:0<Z:=by by_contra h;rw [Nat.eq_zero_of_not_pos h,zero_mul] at hZeq;exact (Nat.mul_pos hF (sig_pos hR)).ne' hZeq.symm
  have hz:v 2 R=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hR2.symm)
  have hh:=congrArg (v 2) hZeq
  rw [v_mul hZ hR,v_mul hF (sig_pos hR),hz,add_zero] at hh
  exact hh

theorem single_mixed {p q a b S R:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hR2:R.Coprime 2)
    (hPay:Den R∣G q (b+v q (G 2 S)+v q (sig R)+1))
    (hRes:2^(S-1)∣G q (b+v q (G 2 S)+v q (sig R)+1)*sig R)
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
  have hRpaid:R∣G q (y+1)*sig R:=(ResidualPoweredCoupon.paid_iff hR hF).mp hPay
  have h2paid:2^(S-1)∣G q (y+1)*sig R:=hRes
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

theorem two_rows_mixed {p q a b S U R g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S) (hU:0<U) (_hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hSame:v q (G 2 S)=v q (G 2 U)) (hDiff:v p (G 2 S)%g≠v p (G 2 U)%g)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hR2:R.Coprime 2)
    (hPay:Den R∣G q (b+v q (G 2 S)+v q (sig R)+1))
    (hRes:2^(max S U-1)∣G q (b+v q (G 2 S)+v q (sig R)+1)*sig R):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let B:=b+v q (G 2 S)+v q (sig R)+1
  let X:=a+v p (G q B)+v p (sig R)+1
  have hResS:= (pow_dvd_pow 2 (show S-1≤max S U-1 by have h:=le_max_left S U;omega)).trans hRes
  have hResU:= (pow_dvd_pow 2 (show U-1≤max S U-1 by have h:=le_max_right S U;omega)).trans hRes
  by_cases hBad:g∣a+v p (G q B)+v p (sig R)+v p (G 2 S)+1
  · have hGood:¬g∣a+v p (G q B)+v p (sig R)+v p (G 2 U)+1:=by
      intro h2
      have h1:g∣X+v p (G 2 S):=by unfold X;rw [show a+v p (G q B)+v p (sig R)+1+v p (G 2 S)=a+v p (G q B)+v p (sig R)+v p (G 2 S)+1 by omega]; exact hBad
      have h2':g∣X+v p (G 2 U):=by unfold X;rw [show a+v p (G q B)+v p (sig R)+1+v p (G 2 U)=a+v p (G q B)+v p (sig R)+v p (G 2 U)+1 by omega];exact h2
      exact hDiff (Nat.ModEq.add_left_cancel' X ((Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr h2').symm))
    exact single_mixed hp hq hpq hp3 ha hb hU hR hRC hR2 (by rwa [←hSame]) (by rwa [←hSame])
      (by rw [←hSame];exact fun h=>hGood ((hGate _).mp h))
  · exact single_mixed hp hq hpq hp3 ha hb hS hR hRC hR2 hPay hResS
      (fun h=>hBad ((hGate _).mp h))

theorem mixed_walk_menu {p q a b T U K g N R:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hT:0<T) (hU:0<U) (hTQ:q∣G 2 T) (hUQ:q∣G 2 U)
    (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l) (hSame:v q (G 2 T)=v q (G 2 U))
    (hDiff:v p (G 2 T)%g≠v p (G 2 U)%g) (hK:max T U-1≤v 2 (G q (b+v q (G 2 T)+K+1))+K)
    (hW:ResidualWalk.Walk p q (G q (b+v q (G 2 T)+K+1)) N R)
    (hSize:max T U*q^(K-v q (sig R))-1≤v 2 (G q (b+v q (G 2 T)+K+1))+v 2 (sig R)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let F:=G q (b+v q (G 2 T)+K+1)
  have hF:0<F:=Gpos _ _ (by omega)
  by_cases hc:K≤v q (sig R)
  · obtain ⟨M,P,hM,hP,hPQ⟩:=ResidualWalk.walk_prefix hF hW hc
    obtain ⟨hP0,hPC,hP2,hPP,hPB,hPN⟩:=ResidualWalk.invariant hF hP
    have hM':K≤M:=by omega
    have hV:M≤v 2 (sig P):=(Nat.prime_two.pow_dvd_iff_le_factorization (sig_pos hP0).ne').mp hPB
    have hDebt:2^(max T U-1)∣F*sig P:=by
      apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_pos hF (sig_pos hP0)).ne').mpr
      change max T U-1≤v 2 (F*sig P)
      rw [v_mul hF (sig_pos hP0)]
      change max T U-1≤v 2 F+K at hK
      omega
    exact two_rows_mixed hp hq hpq hp3 ha hb hT hU hg hGate hSame hDiff hP0 hPC hP2
      (by rwa [hPQ]) (by rwa [hPQ])
  · let i:=K-v q (sig R)
    let S:=T*q^i
    let S':=U*q^i
    have hS:0<S:=Nat.mul_pos hT (pow_pos hq.pos _)
    have hS':0<S':=Nat.mul_pos hU (pow_pos hq.pos _)
    obtain ⟨hR,hRC,hR2,hRP,hRB,hRN⟩:=ResidualWalk.invariant hF hW
    obtain ⟨hVS,hVS',hVP,hVP'⟩:=AdaptiveBinaryMenu.menu_steps hp hq hpq hp3 hT hU hTQ hUQ hSame i
    have hM:max S S'≤max T U*q^i:=max_le (Nat.mul_le_mul_right _ (le_max_left _ _)) (Nat.mul_le_mul_right _ (le_max_right _ _))
    have hDebt:2^(max S S'-1)∣F*sig R:=by
      apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_pos hF (sig_pos hR)).ne').mpr
      change max S S'-1≤v 2 (F*sig R)
      rw [v_mul hF (sig_pos hR)]
      exact (Nat.sub_le_sub_right hM _).trans hSize
    have hEq:b+v q (G 2 S)+v q (sig R)+1=b+v q (G 2 T)+K+1:=by
      change b+v q (G 2 (T*q^i))+v q (sig R)+1=_
      rw [hVS]
      unfold i
      omega
    exact two_rows_mixed hp hq hpq hp3 ha hb hS hS' hg hGate (hVS.trans hVS'.symm)
      (by rw [show S=T*q^i from rfl,show S'=U*q^i from rfl,hVP,hVP'];exact hDiff)
      hR hRC hR2 (by rwa [hEq]) (by rwa [hEq])
/-- Direct stock is a special case of paid walks. Exact residual
payment allows the same proof to use powered descendants later. -/
theorem stock_walk {p q F:ℕ} (hp:p.Prime) (hq:q.Prime) (hF:0<F)
    (V:Finset ℕ) (hV:∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣F∧v q (r+1)≤1):
    ResidualWalk.Walk p q F V.card (∏r∈V,r):=by
  classical
  induction V using Finset.induction_on with
  | empty => simp;exact ResidualWalk.Walk.base
  | @insert r V hnot ih =>
    have hRV:=hV r (Finset.mem_insert_self _ _)
    have hV':∀s∈V,s.Prime∧s≠2∧s≠p∧s≠q∧s∣F∧v q (s+1)≤1:=fun s hs=>hV s (Finset.mem_insert_of_mem hs)
    have hW:=ih hV'
    let R:=∏s∈V,s
    obtain ⟨hR,hRC,hR2,hRP,_,_⟩:=ResidualWalk.invariant hF hW
    have hRr:R.Coprime r:=by
      apply Nat.Coprime.prod_left
      intro s hs
      exact (Nat.coprime_primes (hV' s hs).1 hRV.1).mpr (fun he=>hnot (he ▸ hs))
    have hSub:insert r V⊆F.primeFactors:=fun s hs=>Nat.mem_primeFactors.mpr ⟨(hV s hs).1,(hV s hs).2.2.2.2.1,hF.ne'⟩
    have hD:(∏s∈insert r V,s)∣F:=(Finset.prod_dvd_prod_of_subset _ _ _ hSub).trans (Nat.prod_primeFactors_dvd _)
    rw [Finset.prod_insert hnot,mul_comm] at hD
    have hPaid:Den (R*r)∣F:=(ResidualPoweredCoupon.paid_iff (Nat.mul_pos hR hRV.1.pos) hF).mpr (dvd_mul_of_dvd_left hD _)
    have hrPay:Den r∣(F*sig R)/R:=(ResidualPoweredCoupon.append_iff hF hR hRV.1.pos hRr hRP).mp hPaid
    have hrQ:v q (sig r)≤1:=by rw [sigprime hRV.1];exact hRV.2.2.2.2.2
    rw [Finset.card_insert_of_notMem hnot,Finset.prod_insert hnot,mul_comm]
    exact ResidualWalk.Walk.step hW hRV.1.pos (RootPairCoupon.root_coprime hp hq hRV.1 hRV.2.2.1 hRV.2.2.2.1)
      ((Nat.coprime_primes hRV.1 Nat.prime_two).mpr hRV.2.1) hRr hrPay hrQ (RootPairCoupon.prime_even_sigma hRV.1 hRV.2.1)

/-- Hybrid actual-layer condition with donor count plus native
dyadic valuation. Source self-funding reduces the necessary q-lift
starting credit K as well as the binary debt itself. -/
theorem mixed_squarefree_strip {p q b T U K g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hb:0<b) (hT:0<T) (hU:0<U) (hTQ:q∣G 2 T) (hUQ:q∣G 2 U)
    (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l) (hSame:v q (G 2 T)=v q (G 2 U))
    (hDiff:v p (G 2 T)%g≠v p (G 2 U)%g)
    (hK:max T U-1≤v 2 (G q (b+v q (G 2 T)+K+1))+K)
    (I:Finset ℕ)
    (hCard:max T U*q^K+(b+v q (G 2 T)+K+1).primeFactors.card≤I.card+v 2 (G q (b+v q (G 2 T)+K+1)))
    (hI:∀d∈I,1<d∧Odd d∧Squarefree d∧d∣b+v q (G 2 T)+K+1):
    ∀a:ℕ,0<a→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  let B:=b+v q (G 2 T)+K+1
  let F:=G q B
  have hB:0<B:=by omega
  have hF:0<F:=Gpos _ _ hB
  obtain ⟨V,hVC,hV⟩:=SquarefreeLayerSharp.root_count hq (by omega :3≤q) hB I hI
  let W:=V.erase p
  have hWC:max T U*q^K-1≤W.card+v 2 F:=by
    change max T U*q^K+B.primeFactors.card≤I.card+v 2 F at hCard
    unfold W
    by_cases h:p∈V
    · rw [Finset.card_erase_of_mem h];omega
    · rw [Finset.erase_eq_of_notMem h];omega
  have hW':∀r∈W,r.Prime∧r≠2∧r≠p∧r≠q∧r∣F∧v q (r+1)≤1:=by
    intro r hr
    obtain ⟨hp',hV'⟩:=Finset.mem_erase.mp hr
    obtain ⟨hrP,hr2,hrq,hrD,hrV⟩:=hV r hV'
    exact ⟨hrP,hr2,hp',hrq,hrD,hrV⟩
  have hW:=stock_walk hp hq hF W hW'
  obtain ⟨hR,hRC,hR2,hRP,hRB,hRN⟩:=ResidualWalk.invariant hF hW
  have hV2:W.card≤v 2 (sig (∏r∈W,r)):=(Nat.prime_two.pow_dvd_iff_le_factorization (sig_pos hR).ne').mp hRB
  have hBound:max T U*q^(K-v q (sig (∏r∈W,r)))≤max T U*q^K:=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.pos (Nat.sub_le _ _))
  intro a ha
  exact mixed_walk_menu hp hq hpq hp3 ha hb hT hU hTQ hUQ hg hGate hSame hDiff hK hW (by
    change max T U*q^(K-v q (sig (∏r∈W,r)))-1≤v 2 F+v 2 (sig (∏r∈W,r))
    omega)
#print axioms stock_walk
#print axioms mixed_squarefree_strip
#print axioms residual_v2
#print axioms single_mixed
#print axioms two_rows_mixed
#print axioms mixed_walk_menu
end MixedDyadicWalk
