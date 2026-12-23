import SmallDivisorReserve
namespace ArbitraryCreditReserve
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 9000000
theorem close {p q a b j H:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (ha:0<a) (hb:0<b) (hH:0<H) (hHC:H.Coprime (p*q))
    (hP:v p (sig H)=j) (hQ:v q (sig H)=0)
    (hPay:Den H∣G p (a+v p (G q (b+1))+j+1))
    (hQuiet:¬q∣G p (a+v p (G q (b+1))+j+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let x:=a+v p (G q (b+1))+j
  have hz:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd hQuiet
  have hm:0<p^x*q^b*H:=Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH
  exact ⟨p^x*q^b*H,hm,(PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr
    ⟨by unfold x;omega,by omega,hPay.trans (dvd_mul_right _ _)⟩⟩

theorem amplify {p q E R F j:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hR:0<R) (hC:R.Coprime (p*q)) (h2:R.Coprime 2) (hF:0<F)
    (hPay:R∣F) (hN:v p (sig R)=0) (hRes:2^E∣sig R)
    (hBP:v p (G 2 (E+1))=j) (hBQ:v q (G 2 (E+1))=0):
    0<R*2^E∧(R*2^E).Coprime (p*q)∧v p (sig (R*2^E))=j∧
    v q (sig (R*2^E))=v q (sig R)∧Den (R*2^E)∣F:=by
  have hH:0<R*2^E:=Nat.mul_pos hR (pow_pos (by decide) _)
  have hC2:(2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right
    ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
  have hS:sig (R*2^E)=sig R*G 2 (E+1):=by rw [sigmul (h2.pow_right E),gpow Nat.prime_two]
  refine ⟨hH,hC.mul_left (hC2.pow_left _),?_,?_,?_⟩
  · rw [hS,v_mul (sig_pos hR) (Gpos _ _ (by omega)),hN,hBP,zero_add]
  · rw [hS,v_mul (sig_pos hR) (Gpos _ _ (by omega)),hBQ,add_zero]
  · apply UniformNeutralShift.debt_of_paid hH hF
    rw [hS]
    exact (Nat.mul_dvd_mul hPay hRes).trans (by
      rw [←mul_assoc];exact dvd_mul_right _ _)

theorem bank {p q F c:ℕ} (hp:p.Prime) (hq:q.Prime) (hF:0<F) (V:Finset ℕ)
    (hV:∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣F∧v p (r+1)=c∧¬q∣r+1):
    let R:=∏r∈V,r
    0<R ∧ R.Coprime (p*q) ∧ R.Coprime 2 ∧ R∣F ∧ v p (sig R)=V.card*c ∧ v q (sig R)=0 ∧ 2^V.card∣sig R:=by
  classical
  dsimp
  let R:=∏r∈V,r
  have hR:0<R:=Finset.prod_pos (fun r hr=>(hV r hr).1.pos)
  have hC:R.Coprime (p*q):=by
    apply Nat.Coprime.prod_left
    intro r hr
    exact RootPairCoupon.root_coprime hp hq (hV r hr).1 (hV r hr).2.2.1 (hV r hr).2.2.2.1
  have h2:R.Coprime 2:=by
    apply Nat.Coprime.prod_left
    intro r hr
    exact (Nat.coprime_primes (hV r hr).1 Nat.prime_two).mpr (hV r hr).2.1
  have hSub:V⊆F.primeFactors:=fun r hr=>Nat.mem_primeFactors.mpr ⟨(hV r hr).1,(hV r hr).2.2.2.2.1,hF.ne'⟩
  have hPay:R∣F:=(Finset.prod_dvd_prod_of_subset V F.primeFactors _ hSub).trans (Nat.prod_primeFactors_dvd _)
  have hSig:sig R=∏r∈V,(r+1):=by
    unfold R
    rw [ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
    · exact Finset.prod_congr rfl (fun r hr=>sigprime (hV r hr).1)
    · intro r hr s hs hne
      exact (Nat.coprime_primes (hV r hr).1 (hV s hs).1).mpr hne
  refine ⟨hR,hC,h2,hPay,?_,?_,?_⟩
  · rw [hSig]
    unfold v
    rw [Nat.factorization_prod_apply (fun r _=>Nat.succ_ne_zero r)]
    rw [show (∑ r∈V,(Nat.factorization (r+1)) p)=∑ _r∈V,c from Finset.sum_congr rfl (fun r hr=>(hV r hr).2.2.2.2.2.1)]
    simp
  · rw [hSig]
    unfold v
    rw [Nat.factorization_prod_apply (fun r _=>Nat.succ_ne_zero r)]
    exact Finset.sum_eq_zero (fun r hr=>Nat.factorization_eq_zero_of_not_dvd (hV r hr).2.2.2.2.2.2)
  · rw [hSig,←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro r hr
    exact Nat.dvd_of_mod_eq_zero (by have hh:=Nat.odd_iff.mp ((hV r hr).1.odd_of_ne_two (hV r hr).2.1);omega)

/-- A stock of E+j-1 distinct low-charge, q-neutral roots is enough:
either j unit roots, or E neutral roots financing the binary row. -/
theorem split_bank {p q a b j E:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hj:0<j)
    (hBP:v p (G 2 (E+1))=j) (hBQ:v q (G 2 (E+1))=0)
    (hQuiet:¬q∣G p (a+v p (G q (b+1))+j+1))
    (V:Finset ℕ) (hCard:E+j-1≤V.card)
    (hV:∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣G p (a+v p (G q (b+1))+j+1)∧v p (r+1)≤1∧¬q∣r+1):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  let F:=G p (a+v p (G q (b+1))+j+1)
  have hF:0<F:=Gpos _ _ (by omega)
  let U:=V.filter (fun r=>v p (r+1)=1)
  have hUV:U⊆V:=Finset.filter_subset _ _
  by_cases hU:j≤U.card
  · obtain ⟨W,hWU,hWC⟩:=Finset.exists_subset_card_eq hU
    have hWV:W⊆V:=hWU.trans hUV
    obtain ⟨hR,hRC,hR2,hRP,hRN,hRQ,_⟩:=bank (c:=1) hp hq hF W (by
      intro r hr
      obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=hV r (hWV hr)
      exact ⟨h1,h2,h3,h4,h5,(Finset.mem_filter.mp (hWU hr)).2,h7⟩)
    have hD:=UniformNeutralShift.debt_of_paid hR hF (dvd_mul_of_dvd_left hRP _)
    exact close hp hq hpq ha hb hR hRC (by simpa [hWC] using hRN) hRQ hD hQuiet
  · let W:=V\U
    have hWV:W⊆V:=sdiff_subset
    have hWC:E≤W.card:=by unfold W;rw [Finset.card_sdiff_of_subset hUV];omega
    obtain ⟨hR,hRC,hR2,hRP,hRN,hRQ,hRB⟩:=bank (c:=0) hp hq hF W (by
      intro r hr
      obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=hV r (hWV hr)
      have hN:v p (r+1)≠1:=fun hh=>(Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨hWV hr,hh⟩)
      exact ⟨h1,h2,h3,h4,h5,by omega,h7⟩)
    obtain ⟨hH,hHC,hHP,hHQ,hHD⟩:=amplify hp hq hpq hp3 hR hRC hR2 hF hRP
      (by simpa using hRN) ((pow_dvd_pow 2 hWC).trans hRB) hBP hBQ
    exact close hp hq hpq ha hb hH hHC hHP (hHQ.trans hRQ) hHD hQuiet

theorem small_prime_reserve_general {p q a b E j:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hj:0<j)
    (hBP:v p (G 2 (E+1))=j) (hBQ:v q (G 2 (E+1))=0)
    (hQuiet:¬q∣G p (a+v p (G q (b+1))+j+1))
    (I:Finset ℕ) (hCount:E+j-1≤I.card)
    (hI:∀l∈I,l.Prime∧l≠2∧l∣a+v p (G q (b+1))+j+1∧p^l<2*q):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  let L:=a+v p (G q (b+1))+j+1
  let F:=G p L
  have hF:0<F:=Gpos _ _ (by omega)
  have ex(l:ℕ)(hl:l∈I):∃r:ℕ,r.Prime∧r∣G p l∧v p (r+1)≤1:=
    RootPairObstruction.low_root hp (by omega) (hI l hl).1.two_le
  let r:=fun l:ℕ=>if hl:l∈I then Classical.choose (ex l hl) else 0
  have hr(l:ℕ)(hl:l∈I):(r l).Prime∧r l∣G p l∧v p (r l+1)≤1:=by
    unfold r
    rw [dif_pos hl]
    exact Classical.choose_spec (ex l hl)
  have hFund(l:ℕ)(hl:l∈I):r l∣F:=by
    obtain ⟨k,hk⟩:=(hI l hl).2.2.1
    unfold F L
    rw [hk]
    exact (hr l hl).2.1.trans (period_funding (dvd_refl _))
  have hElig(l:ℕ)(hl:l∈I):r l≠2∧r l≠p∧r l≠q:=by
    have h2:r l≠2:=by
      intro he
      have hd:2∣G p l:=he ▸ (hr l hl).2.1
      have hm:=Nat.mod_eq_zero_of_dvd hd
      rw [G_mod_one (by decide :1<2) (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))] at hm
      have ho:=Nat.odd_iff.mp ((hI l hl).1.odd_of_ne_two (hI l hl).2.1)
      omega
    have hp':r l≠p:=fun he=>own_not_dvd hp.one_lt (by have h:= (hI l hl).1.pos;omega) (he ▸ (hr l hl).2.1)
    have hq':r l≠q:=by
      intro he
      have hd:q∣F:=by simpa only [he] using hFund l hl
      exact hQuiet hd
    exact ⟨h2,hp',hq'⟩
  have hQ(l:ℕ)(hl:l∈I):¬q∣r l+1:=by
    intro hh
    have hR2:2∣r l+1:=by
      have ho:=Nat.odd_iff.mp ((hr l hl).1.odd_of_ne_two (hElig l hl).1)
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hCQ:(2:ℕ).Coprime q:=(Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
    have hBound:=Nat.le_of_dvd (Nat.succ_pos (r l)) (hCQ.mul_dvd_of_dvd_of_dvd hR2 hh)
    have hRoot:=Nat.le_of_dvd (Gpos p l (hI l hl).1.pos) (hr l hl).2.1
    have hGeom:=PairGateContraction.geom_lt hp.two_le l
    have hSmall: p^l<2*q:=(hI l hl).2.2.2
    omega
  have hInj:Set.InjOn r I:=by
    intro i hi j hj heq
    obtain ⟨d,hd,hGate⟩:=OneCarrierWindow.exact_gate hp (hr i hi).1 (hElig i hi).2.1.symm
    have hiD:d∣i:=(hGate _).mp (hr i hi).2.1
    have hjD:d∣j:=(hGate _).mp (heq.symm ▸ (hr j hj).2.1)
    have hiP: i.Prime:=(hI i hi).1
    have hjP: j.Prime:=(hI j hj).1
    have hiE:d=i:=(hiP.eq_one_or_self_of_dvd d hiD).resolve_left (by omega)
    have hjE:d=j:=(hjP.eq_one_or_self_of_dvd d hjD).resolve_left (by omega)
    omega
  let V:=I.image r
  have hVCard:V.card=I.card:=card_image_of_injOn hInj
  have hV(l:ℕ)(hl:l∈V):l.Prime∧l≠2∧l≠p∧l≠q∧l∣F∧v p (l+1)≤1∧¬q∣l+1:=by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hl
    exact ⟨(hr i hi).1,(hElig i hi).1,(hElig i hi).2.1,(hElig i hi).2.2,hFund i hi,(hr i hi).2.2,hQ i hi⟩
  exact split_bank hp hq hpq hp3 ha hb hj hBP hBQ hQuiet V (by omega) hV

/-- Adjacent binary rows cover an exact two-length strip for every
odd p, including p with high base-2 Wieferich charge. Require both
consecutive shifted lengths to have enough small odd prime divisors;
one must be q-quiet. -/
theorem adjacent_small_divisor_strip {p q a b T:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hT:0<T) (hP:p∣G 2 T) (hQ:¬q∣G 2 (T*p))
    (I J:Finset ℕ)
    (hIcard:T-1+v p (G 2 T)-1≤I.card)
    (hJcard:T*p-1+(v p (G 2 T)+1)-1≤J.card)
    (hI:∀l∈I,l.Prime∧l≠2∧l∣a+v p (G q (b+1))+v p (G 2 T)+1∧p^l<2*q)
    (hJ:∀l∈J,l.Prime∧l≠2∧l∣a+v p (G q (b+1))+(v p (G 2 T)+1)+1∧p^l<2*q):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hTL:0<T*p:=Nat.mul_pos hT hp.pos
  have hPstep:=UniversalBinaryShift.p_step hp hp3 hT hP
  have hPos:0<v p (G 2 T):=by
    have hh:1≤v p (G 2 T):=(hp.pow_dvd_iff_le_factorization (Gpos 2 T hT).ne').mp (by simpa using hP)
    omega
  have hQ0:¬q∣G 2 T:=fun h=>hQ (h.trans (period_funding (dvd_refl _)))
  have hZ0:v q (G 2 (T-1+1))=0:=by
    rw [show T-1+1=T by omega];exact Nat.factorization_eq_zero_of_not_dvd hQ0
  have hZ1:v q (G 2 (T*p-1+1))=0:=by
    rw [show T*p-1+1=T*p by omega];exact Nat.factorization_eq_zero_of_not_dvd hQ
  by_cases hActive:q∣G p (a+v p (G q (b+1))+v p (G 2 T)+1)
  · have hQuiet:¬q∣G p (a+v p (G q (b+1))+(v p (G 2 T)+1)+1):=by
      have hh:=next_quiet hq (Nat.not_dvd_of_pos_of_lt hp.pos hpq) hActive
      rwa [show a+v p (G q (b+1))+v p (G 2 T)+1+1=a+v p (G q (b+1))+(v p (G 2 T)+1)+1 by omega] at hh
    exact small_prime_reserve_general hp hq hpq hp3 ha hb (by omega :0<v p (G 2 T)+1)
      (by rw [show T*p-1+1=T*p by omega,hPstep]) hZ1 hQuiet J hJcard hJ
  · exact small_prime_reserve_general hp hq hpq hp3 ha hb hPos
      (by rw [show T-1+1=T by omega]) hZ0 hActive I hIcard hI

#print axioms adjacent_small_divisor_strip
#print axioms small_prime_reserve_general
#print axioms split_bank
end ArbitraryCreditReserve
