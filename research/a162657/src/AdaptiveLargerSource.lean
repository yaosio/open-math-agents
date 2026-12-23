import SourceMarkerReserve
namespace AdaptiveLargerSource
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 9000000
theorem bank {p q F:ℕ} (hp:p.Prime) (hq:q.Prime) (hF:0<F) (V:Finset ℕ)
    (hV:∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣F∧v q (r+1)≤1):
    let R:=∏r∈V,r
    0<R ∧ R.Coprime (p*q) ∧ R.Coprime 2 ∧ R∣F ∧ v q (sig R)=(V.filter (fun r=>v q (r+1)=1)).card ∧ 2^V.card∣sig R:=by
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
    change (∑ r∈V,v q (r+1))=(V.filter (fun r=>v q (r+1)=1)).card
    rw [show (V.filter (fun r=>v q (r+1)=1)).card=∑ _r∈V.filter (fun r=>v q (r+1)=1),(1:ℕ) by simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    have h:= (hV r hr).2.2.2.2.2
    by_cases he:v q (r+1)=1
    · simp [he]
    · have hz:v q (r+1)=0:=by omega
      simp [hz]
  · rw [hSig,←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro r hr
    exact Nat.dvd_of_mod_eq_zero (by have hh:=Nat.odd_iff.mp ((hV r hr).1.odd_of_ne_two (hV r hr).2.1);omega)


theorem q_credit_steps {q T:ℕ} (hq:q.Prime) (hq3:3≤q)
    (hT:0<T) (hQ:q∣G 2 T) (i:ℕ):
    v q (G 2 (T*q^i))=v q (G 2 T)+i:=by
  induction i with
  | zero=>simp
  | succ i ih=>
    have hi:0<T*q^i:=Nat.mul_pos hT (pow_pos hq.pos _)
    have hQ':q∣G 2 (T*q^i):=period_funding hQ
    rw [pow_succ,←mul_assoc,UniversalBinaryShift.p_step hq hq3 hi hQ',ih]
    omega

/-- A stock at one fixed corrected larger-source length suffices even
if every donor can charge q by 0 or 1 and can charge p arbitrarily.
Vary the binary q-valuation to absorb the unknown donor charge, then
choose an adjacent p-valuation to avoid the return gate. -/
theorem low_stock {p q a b T K:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hT:0<T) (hP:p∣G 2 T) (hQ:q∣G 2 T)
    (hK:T*p-1≤K)
    (V:Finset ℕ)
    (hCard:T*q^(K-(V.filter (fun r=>v q (r+1)=1)).card)*p-1≤V.card)
    (hV:∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣G q (b+v q (G 2 T)+K+1)∧v q (r+1)≤1):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  let k:=v q (G 2 T)
  let B:=b+k+K+1
  let F:=G q B
  have hF:0<F:=Gpos _ _ (by omega)
  let U:=V.filter (fun r=>v q (r+1)=1)
  have hUV:U⊆V:=Finset.filter_subset _ _
  have hq3:3≤q:=by omega
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  by_cases hC:K≤U.card
  · obtain ⟨W,hWU,hWC⟩:=Finset.exists_subset_card_eq hC
    have hWV:W⊆V:=hWU.trans hUV
    obtain ⟨hR,hRC,hR2,hRP,hRN,hRB⟩:=bank hp hq hF W (fun r hr=>hV r (hWV hr))
    have hFilt:W.filter (fun r=>v q (r+1)=1)=W:=Finset.filter_eq_self.mpr (fun r hr=>(Finset.mem_filter.mp (hWU hr)).2)
    rw [hFilt,hWC] at hRN
    exact ShiftedCommonReserve.close hp hq hpq hp3 ha hb hg hGate hT
      (UniversalBinaryShift.p_step hp hp3 hT hP) (UniversalBinaryShift.q_step hp hq hpq hp3 hT hQ)
      hR hRC hR2 (by rwa [hRN]) ((pow_dvd_pow 2 (by omega :T*p-1≤W.card)).trans hRB)
  · let i:=K-U.card
    let S:=T*q^i
    have hS:0<S:=Nat.mul_pos hT (pow_pos hq.pos _)
    have hP':p∣G 2 S:=period_funding hP
    have hQ':q∣G 2 S:=period_funding hQ
    have hSi:S*p-1≤V.card:=hCard
    obtain ⟨hR,hRC,hR2,hRP,hRN,hRB⟩:=bank hp hq hF V hV
    have hVQ:v q (G 2 S)=k+i:=q_credit_steps hq hq3 hT hQ i
    have hEq:k+i+U.card=k+K:=by unfold i;omega
    have hPay':(∏r∈V,r)∣G q (b+v q (G 2 S)+v q (sig (∏r∈V,r))+1):=by
      rw [hVQ,hRN,show b+(k+i)+(V.filter (fun r=>v q (r+1)=1)).card+1=b+k+K+1 by change b+(k+i)+U.card+1=b+k+K+1;omega]
      exact hRP
    exact ShiftedCommonReserve.close hp hq hpq hp3 ha hb hg hGate hS
      (UniversalBinaryShift.p_step hp hp3 hS hP') (UniversalBinaryShift.q_step hp hq hpq hp3 hS hQ')
      hR hRC hR2 hPay' ((pow_dvd_pow 2 hSi).trans hRB)

/-- For EVERY odd prime pair, enough distinct squarefree odd divisors
of the corrected larger-source length suffice for ALL receiver
exponents. No parity, q residue, q marker, q-neutrality, size cutoff,
or fixed p/2 amplifier needed. -/
theorem squarefree_source_strip {p q b T K:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hb:0<b) (hT:0<T) (hP:p∣G 2 T) (hQ:q∣G 2 T) (hK:T*p-1≤K)
    (I:Finset ℕ) (hCard:2*(T*q^K*p)≤I.card)
    (hI:∀d∈I,1<d∧Odd d∧Squarefree d∧d∣b+v q (G 2 T)+K+1):
    ∀a:ℕ,0<a→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  have hq3:3≤q:=by omega
  obtain ⟨V,hVC,hV⟩:=SquarefreeLayerStock.roots hq hq3 I hI
  let W:=V.erase p
  have hWC:T*q^K*p-1≤W.card:=by
    unfold W
    by_cases h:p∈V
    · rw [Finset.card_erase_of_mem h];omega
    · rw [Finset.erase_eq_of_notMem h];omega
  have hBound:T*q^(K-(W.filter (fun r=>v q (r+1)=1)).card)*p≤T*q^K*p:=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.pos (Nat.sub_le _ _)))
  intro a ha
  exact low_stock hp hq hpq hp3 ha hb hT hP hQ hK W (by omega) (by
    intro r hr
    have hrp: r≠p:=(Finset.mem_erase.mp hr).1
    obtain ⟨hP,h2,hq',hD,hV,_⟩:=hV r (Finset.mem_erase.mp hr).2
    exact ⟨hP,h2,hrp,hq',hD,hV⟩)

#print axioms bank
#print axioms q_credit_steps
#print axioms low_stock
#print axioms squarefree_source_strip
end AdaptiveLargerSource
