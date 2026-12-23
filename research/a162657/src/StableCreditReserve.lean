import ArbitraryCreditReserve
namespace StableCreditReserve
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 9000000
theorem bank {p q F:ℕ} (hp:p.Prime) (hq:q.Prime) (hF:0<F) (V:Finset ℕ)
    (hV:∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣F∧v p (r+1)≤1∧¬q∣r+1):
    let R:=∏r∈V,r
    0<R ∧ R.Coprime (p*q) ∧ R.Coprime 2 ∧ R∣F ∧ v p (sig R)=(V.filter (fun r=>v p (r+1)=1)).card ∧ v q (sig R)=0 ∧ 2^V.card∣sig R:=by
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
    change (∑ r∈V,v p (r+1))=(V.filter (fun r=>v p (r+1)=1)).card
    rw [show (V.filter (fun r=>v p (r+1)=1)).card=∑ _r∈V.filter (fun r=>v p (r+1)=1),(1:ℕ) by simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    have h:= (hV r hr).2.2.2.2.2.1
    by_cases he:v p (r+1)=1
    · simp [he]
    · have hz:v p (r+1)=0:=by omega
      simp [hz]
  · rw [hSig]
    unfold v
    rw [Nat.factorization_prod_apply (fun r _=>Nat.succ_ne_zero r)]
    exact Finset.sum_eq_zero (fun r hr=>Nat.factorization_eq_zero_of_not_dvd (hV r hr).2.2.2.2.2.2)
  · rw [hSig,←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro r hr
    exact Nat.dvd_of_mod_eq_zero (by have hh:=Nat.odd_iff.mp ((hV r hr).1.odd_of_ne_two (hV r hr).2.1);omega)

/-- Binary charge can be increased one unit at a time while the other
target credit stays fixed, provided both target primes divide the row. -/
theorem credit_steps {p q T:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hT:0<T) (hP:p∣G 2 T) (hQ:q∣G 2 T) (i:ℕ):
    v p (G 2 (T*p^i))=v p (G 2 T)+i ∧ v q (G 2 (T*p^i))=v q (G 2 T):=by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi:0<T*p^i:=Nat.mul_pos hT (pow_pos hp.pos _)
    have hP':p∣G 2 (T*p^i):=period_funding hP
    have hQ':q∣G 2 (T*p^i):=period_funding hQ
    rw [pow_succ,←mul_assoc,UniversalBinaryShift.p_step hp hp3 hi hP',
      UniversalBinaryShift.q_step hp hq hpq hp3 hi hQ',ih.1,ih.2]
    exact ⟨by omega,rfl⟩

/-- Exact coupon with arbitrary binary credits at BOTH targets. -/
theorem paid_binary {p q a b R S j k c:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hR2:R.Coprime 2)
    (hRP:R∣G p (a+v p (G q (b+k+1))+j+c+1)) (hRB:2^(S-1)∣sig R)
    (hVP:v p (G 2 S)=j) (hVQ:v q (G 2 S)=k)
    (hRN:v p (sig R)=c) (hRQ:v q (sig R)=0)
    (hQuiet:¬q∣G p (a+v p (G q (b+k+1))+j+c+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let H:=R*2^(S-1)
  let x:=a+v p (G q (b+k+1))+j+c
  let y:=b+k
  have hH:0<H:=Nat.mul_pos hR (pow_pos (by decide) _)
  have hC2:(2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right
    ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
  have hHC:H.Coprime (p*q):=hRC.mul_left (hC2.pow_left _)
  have hSig:sig H=sig R*G 2 S:=by unfold H;rw [sigmul (hR2.pow_right _),gpow Nat.prime_two,show S-1+1=S by omega]
  have hP:v p (sig H)=c+j:=by rw [hSig,v_mul (sig_pos hR) (Gpos _ _ hS),hRN,hVP]
  have hQ:v q (sig H)=k:=by rw [hSig,v_mul (sig_pos hR) (Gpos _ _ hS),hRQ,hVQ,zero_add]
  have hPay:Den H∣G p (x+1):=by
    apply UniformNeutralShift.debt_of_paid hH (Gpos _ _ (by omega))
    rw [hSig]
    exact (Nat.mul_dvd_mul hRP hRB).trans (by rw [←mul_assoc];exact dvd_mul_right _ _)
  have hZero:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd hQuiet
  exact ⟨p^x*q^y*H,Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH,
    (PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr
    ⟨by unfold x y;omega,by unfold y;omega,hPay.trans (dvd_mul_right _ _)⟩⟩

/-- Credit controlled despite unknown mixture of neutral and unit
roots. When both target primes charge the binary row, a fixed stock
of sufficient low-credit roots can repair the target by varying the
binary length over T*p^i, 0≤i≤K. No Wieferich hypothesis. -/
theorem low_stock {p q a b T K:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hT:0<T) (hP:p∣G 2 T) (hQ:q∣G 2 T)
    (hK:T-1≤K)
    (hQuiet:¬q∣G p (a+v p (G q (b+v q (G 2 T)+1))+v p (G 2 T)+K+1))
    (V:Finset ℕ) (hCard:T*p^(K-(V.filter (fun r=>v p (r+1)=1)).card)-1≤V.card)
    (hV:∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣G p (a+v p (G q (b+v q (G 2 T)+1))+v p (G 2 T)+K+1)∧v p (r+1)≤1∧¬q∣r+1):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  let k:=v q (G 2 T)
  let j:=v p (G 2 T)
  let F:=G p (a+v p (G q (b+k+1))+j+K+1)
  have hF:0<F:=Gpos _ _ (by omega)
  let U:=V.filter (fun r=>v p (r+1)=1)
  have hUV:U⊆V:=Finset.filter_subset _ _
  by_cases hC:K≤U.card
  · obtain ⟨W,hWU,hWC⟩:=Finset.exists_subset_card_eq hC
    have hWV:W⊆V:=hWU.trans hUV
    obtain ⟨hR,hRC,hR2,hRP,hRN,hRQ,hRB⟩:=ArbitraryCreditReserve.bank (c:=1) hp hq hF W (by
      intro r hr
      obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=hV r (hWV hr)
      exact ⟨h1,h2,h3,h4,h5,(Finset.mem_filter.mp (hWU hr)).2,h7⟩)
    exact paid_binary hp hq hpq hp3 ha hb hT hR hRC hR2 hRP ((pow_dvd_pow 2 (by omega :T-1≤W.card)).trans hRB)
      (show v p (G 2 T)=j from rfl) (show v q (G 2 T)=k from rfl)
      (by simpa [hWC] using hRN : v p (sig (∏r∈W,r))=K) hRQ hQuiet
  · let i:=K-U.card
    let S:=T*p^i
    have hS:0<S:=Nat.mul_pos hT (pow_pos hp.pos _)
    have hi:i≤K:=Nat.sub_le _ _
    have hSi:S-1≤V.card:=hCard
    obtain ⟨hR,hRC,hR2,hRP,hRN,hRQ,hRB⟩:=bank hp hq hF V hV
    obtain ⟨hVP,hVQ⟩:=credit_steps hp hq hpq hp3 hT hP hQ i
    have hEq:j+i+U.card=j+K:=by unfold i;omega
    have hPay':(∏r∈V,r)∣G p (a+v p (G q (b+k+1))+(j+i)+U.card+1):=by
      rw [show a+v p (G q (b+k+1))+(j+i)+U.card+1=a+v p (G q (b+k+1))+j+K+1 by omega]
      exact hRP
    have hQuiet':¬q∣G p (a+v p (G q (b+k+1))+(j+i)+U.card+1):=by
      rwa [show a+v p (G q (b+k+1))+(j+i)+U.card+1=a+v p (G q (b+k+1))+j+K+1 by omega]
    exact paid_binary hp hq hpq hp3 ha hb hS hR hRC hR2 hPay'
      ((pow_dvd_pow 2 hSi).trans hRB)
      hVP hVQ hRN hRQ hQuiet'

/-- Select from two consecutive corrected lengths. The binary row may
charge both targets, and the available unit-root count sets the
required reserve independently at the two lengths. -/
theorem two_length_stock {p q a b T K:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hT:0<T) (hP:p∣G 2 T) (hQ:q∣G 2 T) (hK:T-1≤K)
    (V W:Finset ℕ)
    (hVCard:T*p^(K-(V.filter (fun r=>v p (r+1)=1)).card)-1≤V.card)
    (hWCard:T*p^(K+1-(W.filter (fun r=>v p (r+1)=1)).card)-1≤W.card)
    (hV:∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣G p (a+v p (G q (b+v q (G 2 T)+1))+v p (G 2 T)+K+1)∧v p (r+1)≤1∧¬q∣r+1)
    (hW:∀r∈W,r.Prime∧r≠2∧r≠p∧r≠q∧r∣G p (a+v p (G q (b+v q (G 2 T)+1))+v p (G 2 T)+(K+1)+1)∧v p (r+1)≤1∧¬q∣r+1):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  by_cases h:q∣G p (a+v p (G q (b+v q (G 2 T)+1))+v p (G 2 T)+K+1)
  · have hN:=next_quiet hq (Nat.not_dvd_of_pos_of_lt hp.pos hpq) h
    apply low_stock hp hq hpq hp3 ha hb hT hP hQ (show T-1≤K+1 by omega) _ W hWCard hW
    rwa [show a+v p (G q (b+v q (G 2 T)+1))+v p (G 2 T)+K+1+1=a+v p (G q (b+v q (G 2 T)+1))+v p (G 2 T)+(K+1)+1 by omega] at hN
  · exact low_stock hp hq hpq hp3 ha hb hT hP hQ hK h V hVCard hV
#print axioms two_length_stock
#print axioms low_stock
#print axioms paid_binary
#print axioms credit_steps
#print axioms bank
end StableCreditReserve
