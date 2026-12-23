import StockParity
namespace BinarySelfReserve
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 8000000

/-- A p-neutral root product can activate the binary row with one unit
of p-credit. Its q-credit may be arbitrary. -/
theorem amplify {p q E R F:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hR:0<R) (hC:R.Coprime (p*q)) (h2:R.Coprime 2) (hF:0<F)
    (hPay:R∣F) (hN:v p (sig R)=0) (hRes:2^E∣sig R)
    (hBP:v p (G 2 (E+1))=1) (hBQ:v q (G 2 (E+1))=0):
    0<R*2^E∧(R*2^E).Coprime (p*q)∧v p (sig (R*2^E))=1∧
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

/-- Two independently funded neutral banks cover the forward-only
target no matter how both interact with the reverse gate. -/
theorem two_banks {p q a b E R S d:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hGate:∀L,p∣G q L↔d∣L) (hB:¬d∣b+1)
    (hQuiet:¬q∣G p (a+2))
    (hBP:v p (G 2 (E+1))=1) (hBQ:v q (G 2 (E+1))=0)
    (hR:0<R) (hS:0<S) (hRC:R.Coprime (p*q)) (hSC:S.Coprime (p*q))
    (hR2:R.Coprime 2) (hS2:S.Coprime 2) (hRS:R.Coprime S)
    (hRP:R∣G p (a+2)) (hSP:S∣G p (a+2))
    (hRN:v p (sig R)=0) (hSN:v p (sig S)=0)
    (hRB:2^E∣sig R) (hSB:2^E∣sig S):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hF:0<G p (a+2):=Gpos _ _ (by omega)
  obtain ⟨hRT,hRTC,hRVP,hRVQ,hRD⟩:=amplify hp hq hpq hp3 hR hRC hR2 hF hRP hRN hRB hBP hBQ
  obtain ⟨hST,hSTC,hSVP,hSVQ,hSD⟩:=amplify hp hq hpq hp3 hS hSC hS2 hF hSP hSN hSB hBP hBQ
  let j:=v q (sig R)
  let k:=v q (sig S)
  by_cases h1:¬d∣b+j+1
  · exact RootPairCoupon.close hp hq hpq ha hb hRT hRTC hRVP hRD hGate hQuiet (by simpa [j,hRVQ] using h1)
  by_cases h2:¬d∣b+k+1
  · exact RootPairCoupon.close hp hq hpq ha hb hST hSTC hSVP hSD hGate hQuiet (by simpa [k,hSVQ] using h2)
  have hPair:¬d∣b+(j+k)+1:=by
    intro hh
    have hDiff:=Nat.dvd_sub (Nat.dvd_add (not_not.mp h1) (not_not.mp h2)) hh
    rw [show (b+j+1)+(b+k+1)-(b+(j+k)+1)=b+1 by omega] at hDiff
    exact hB hDiff
  have hRSig:sig (R*S)=sig R*sig S:=sigmul hRS
  have hRN':v p (sig (R*S))=0:=by rw [hRSig,v_mul (sig_pos hR) (sig_pos hS),hRN,hSN,add_zero]
  have hRQ':v q (sig (R*S))=j+k:=by rw [hRSig,v_mul (sig_pos hR) (sig_pos hS)]
  have hRB':2^E∣sig (R*S):=by rw [hRSig];exact dvd_mul_of_dvd_left hRB _
  obtain ⟨hRST,hRSTC,hRSTP,hRSTQ,hRSTD⟩:=amplify hp hq hpq hp3 (Nat.mul_pos hR hS)
    (hRC.mul_left hSC) (hR2.mul_left hS2) hF (hRS.mul_dvd_of_dvd_of_dvd hRP hSP) hRN' hRB' hBP hBQ
  exact RootPairCoupon.close hp hq hpq ha hb hRST hRSTC hRSTP hRSTD hGate hQuiet (by rwa [hRSTQ,hRQ'])

/-- A set of neutral roots gives a squarefree funded bank. -/
theorem bank {p q F:ℕ} (hp:p.Prime) (hq:q.Prime) (hF:0<F) (V:Finset ℕ)
    (hV:∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣F∧¬p∣r+1):
    let R:=∏r∈V,r
    0<R ∧ R.Coprime (p*q) ∧ R.Coprime 2 ∧ R∣F ∧ v p (sig R)=0 ∧ 2^V.card∣sig R:=by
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
  refine ⟨hR,hC,h2,hPay,?_,?_⟩
  · rw [hSig]
    unfold v
    rw [Nat.factorization_prod_apply (fun r _=>Nat.succ_ne_zero r)]
    exact Finset.sum_eq_zero (fun r hr=>Nat.factorization_eq_zero_of_not_dvd (hV r hr).2.2.2.2.2)
  · rw [hSig,←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro r hr
    exact Nat.dvd_of_mod_eq_zero (by have hh:=Nat.odd_iff.mp ((hV r hr).1.odd_of_ne_two (hV r hr).2.1);omega)

/-- For any binary unit row, 2E neutral primes in the actual
shifted source suffice. No p/2 rational abundancy amplifier is needed. -/
theorem neutral_card {p q a b E:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hQuietP:¬p∣G q (b+1)) (hQuietQ:¬q∣G p (a+2))
    (hBP:v p (G 2 (E+1))=1) (hBQ:v q (G 2 (E+1))=0)
    (V:Finset ℕ) (hCard:2*E≤V.card)
    (hV:∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣G p (a+2)∧¬p∣r+1):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  obtain ⟨d,hd,hGate⟩:=OneCarrierWindow.exact_gate hq hp (ne_of_gt hpq)
  have hB:¬d∣b+1:=fun hh=>hQuietP ((hGate _).mpr hh)
  obtain ⟨I,hI,hIC⟩:=Finset.exists_subset_card_eq (show E≤V.card by omega)
  let J:=V\I
  have hJC:E≤J.card:=by unfold J;rw [Finset.card_sdiff_of_subset hI,hIC];omega
  have hJV:J⊆V:=sdiff_subset
  have hF:0<G p (a+2):=Gpos _ _ (by omega)
  obtain ⟨hR,hRC,hR2,hRP,hRN,hRB⟩:=bank hp hq hF I (fun r hr=>hV r (hI hr))
  obtain ⟨hS,hSC,hS2,hSP,hSN,hSB⟩:=bank hp hq hF J (fun r hr=>hV r (hJV hr))
  have hRS:(∏r∈I,r).Coprime (∏s∈J,s):=by
    apply Nat.Coprime.prod_left
    intro r hr
    apply Nat.Coprime.prod_right
    intro s hs
    exact (Nat.coprime_primes (hV r (hI hr)).1 (hV s (hJV hs)).1).mpr
      (fun he=> (Finset.mem_sdiff.mp hs).2 (he ▸ hr))
  exact two_banks hp hq hpq hp3 ha hb hGate hB hQuietQ hBP hBQ
     hR hS hRC hSC hR2 hS2 hRS hRP hSP hRN hSN
     (by simpa [hIC] using hRB) ((pow_dvd_pow 2 hJC).trans hSB)
/-- A complementary strip in the SMALLER prime's exponent, for
forward-only cancellation. Negative primitive layers give neutral
roots for p=3 mod 4; all q collisions are permitted. -/
theorem smaller_negative_layers {p q a b E:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (hp4:p%4=3) (ha:0<a) (hb:0<b) (hQuietP:¬p∣G q (b+1))
    (hBP:v p (G 2 (E+1))=1) (hBQ:v q (G 2 (E+1))=0)
    (I:Finset ℕ) (hCount:2*E≤I.card)
    (hI:∀t∈I,∃r i:ℕ,r.Prime∧Odd r∧t=r^(i+1)∧2*t∣a+2):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  by_contra hNo
  have hp3:3≤p:=by omega
  have hPz:v p (G q (b+1))=0:=Nat.factorization_eq_zero_of_not_dvd hQuietP
  have hQuietQ:=GeneralCouponRoughness.shifted_quiet hp hq hpq hNo
  rw [hPz,add_zero] at hQuietQ
  have hpo:Odd p:=hp.odd_of_ne_two (by omega)
  have ex(t:ℕ)(ht:t∈I):∃s:ℕ,s.Prime∧s≠2∧s≠p∧orderOf (p:ZMod s)=2*t:=by
    obtain ⟨r,i,hr,hrO,heq,_⟩:=hI t ht
    obtain ⟨s,hs,hs2,hsp,ho⟩:=PrimitiveLayerSupply.primitive_double_prime_power hp3 hpo hr hrO i
    exact ⟨s,hs,hs2,hsp,by rw [heq];exact ho⟩
  let r:=fun t:ℕ=>if ht:t∈I then Classical.choose (ex t ht) else 0
  have hR(t:ℕ)(ht:t∈I):(r t).Prime∧r t≠2∧r t≠p∧orderOf (p:ZMod (r t))=2*t:=by
    unfold r
    rw [dif_pos ht]
    exact Classical.choose_spec (ex t ht)
  have hInj:Set.InjOn r I:=by
    intro i hi j hj h
    have h1:=(hR i hi).2.2.2
    have h2:=(hR j hj).2.2.2
    rw [h] at h1
    omega
  let V:=I.image r
  have hVCard:V.card=I.card:=card_image_of_injOn hInj
  have hSol:=neutral_card hp hq hpq hp3 ha hb hQuietP hQuietQ hBP hBQ V (by omega) (by
    intro s hs
    obtain ⟨t,ht,rfl⟩:=mem_image.mp hs
    obtain ⟨l,i,hl,hlO,heq,hDiv⟩:=hI t ht
    have hr:=hR t ht
    have ht0:0<t:=by rw [heq];exact pow_pos hl.pos _
    have htO:Odd t:=heq.symm ▸ hlO.pow
    have hPay:=TernaryReserve.order_funds hp.one_lt hr.1 (by omega :1<2*t) hr.2.2.2 hDiv
    have hrq:r t≠q:=fun hh=>hQuietQ (hh ▸ hPay)
    have hNeu:=TernaryNeutralSupply.neutral_of_order_twice_odd hp hr.1 hp4 hr.2.1 hr.2.2.1.symm htO hr.2.2.2
    exact ⟨hr.1,hr.2.1,hr.2.2.1,hrq,hPay,hNeu⟩)
  exact hNo hSol
#print axioms smaller_negative_layers
#print axioms neutral_card
#print axioms amplify
#print axioms two_banks
#print axioms bank
end BinarySelfReserve
