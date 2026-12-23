import SquarefreeLayerStock
namespace SourceMarkerReserve
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 8000000

/-- Every divisor t of the source length containing the larger target q
gives a distinct primitive root >q, and therefore q-neutral. No
restriction on the source residue mod 4, parity, or other factors of t. -/
theorem marker_primes {s q B:ℕ} (hs:3≤s) (hq:q.Prime) (hq3:3≤q)
    (I:Finset ℕ) (hI:∀t∈I,q∣t∧t∣B∧0<t):
    ∃V:Finset ℕ,V.card=I.card∧∀r∈V,r.Prime∧q<r∧r∣G s B∧q∣r-1∧
      ∃t∈I,orderOf (s:ZMod r)=t:=by
  classical
  have ex(t:ℕ)(ht:t∈I):∃r:ℕ,r.Prime∧orderOf (s:ZMod r)=t:=by
    have ht1:1<t:=hq.one_lt.trans_le (Nat.le_of_dvd (hI t ht).2.2 (hI t ht).1)
    exact CompositePrimitiveSupply.exists_prime_of_exact_order hs ht1
      ⟨q,hq,by omega,(hI t ht).1⟩
  let r:=fun t:ℕ=>if ht:t∈I then Classical.choose (ex t ht) else 0
  have hR(t:ℕ)(ht:t∈I):(r t).Prime∧orderOf (s:ZMod (r t))=t:=by
    unfold r
    rw [dif_pos ht]
    exact Classical.choose_spec (ex t ht)
  have hInj:Set.InjOn r I:=by
    intro i hi j hj he
    have h1:=(hR i hi).2
    have h2:=(hR j hj).2
    rw [he] at h1
    omega
  let V:=I.image r
  refine ⟨V,card_image_of_injOn hInj,?_⟩
  intro z hz
  obtain ⟨t,ht,rfl⟩:=mem_image.mp hz
  obtain ⟨hr,ho⟩:=hR t ht
  let _ : Fact (r t).Prime:=⟨hr⟩
  have ht1:1<t:=hq.one_lt.trans_le (Nat.le_of_dvd (hI t ht).2.2 (hI t ht).1)
  have hNZ:(s:ZMod (r t))≠0:=by
    intro h
    rw [h,orderOf_zero] at ho
    omega
  have hD:=ZMod.orderOf_dvd_card_sub_one hNZ
  rw [ho] at hD
  have hQ:q∣r t-1:=(hI t ht).1.trans hD
  have hQle:q≤r t-1:=Nat.le_of_dvd (by have hh:=hr.two_le;omega) hQ
  exact ⟨hr,by omega,TernaryReserve.order_funds (by omega) hr ht1 ho (hI t ht).2.1,hQ,t,ht,ho⟩

theorem neutral_of_marker {q r:ℕ} (hq:3≤q) (hr:0<r) (hD:q∣r-1):¬q∣r+1:=by
  intro hh
  have h2:=Nat.dvd_sub hh hD
  rw [show r+1-(r-1)=2 by omega] at h2
  exact (Nat.not_dvd_of_pos_of_lt (by decide :0<2) (by omega)) h2

/-- Every selected q-marked divisor gives a paid donor, with ZERO
loss to target collisions because its order is already at least q. -/
theorem reserve {p q B E:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (hB:0<B) (I:Finset ℕ) (hCard:E≤I.card)
    (hI:∀t∈I,q∣t∧t∣B):
    ∃R:ℕ,0<R∧R.Coprime (p*q)∧R.Coprime 2∧R∣G q B∧v q (sig R)=0∧2^E∣sig R:=by
  have hq3:3≤q:=by have hh:=hp.two_le;omega
  obtain ⟨V,hVC,hV⟩:=marker_primes hq3 hq hq3 I (fun t ht=>⟨(hI t ht).1,(hI t ht).2,Nat.pos_of_dvd_of_pos (hI t ht).2 hB⟩)
  obtain ⟨R,hR0,hRC,hR2,_,hPay,hQ,hP⟩:=TernaryReserve.collect (M:=1) hp hq (Gpos q B hB) V
    (by
      intro r hr
      obtain ⟨hrP,hrQ,hrD,hrM,_⟩:=hV r hr
      exact ⟨hrP,by omega,by omega,by omega,hrP.not_dvd_one,hrD,neutral_of_marker hq3 hrP.pos hrM⟩)
  exact ⟨R,hR0,hRC,hR2,hPay,hQ,(pow_dvd_pow 2 (show E≤V.card by omega)).trans hP⟩

/-- Every odd prime pair has a larger-source strip based on arbitrary
divisors containing q. All receiver exponents work, no parity or
q mod 4 restriction. M can be the minimal binary return of p. -/
theorem marker_source_strip {p q M:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hM:0<M) (hP:p∣G 2 M):
    ∃T:ℕ,(T=M∨T=M*p)∧∀a b:ℕ,0<a→0<b→
      ∀I:Finset ℕ,T*p-1≤I.card→
      (∀t∈I,q∣t∧t∣b+v q (G 2 T)+1)→
      ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨T,hT,hT0,hPstep,hQstep⟩:=UniversalBinaryShift.adjacent_choice hp hq hpq hp3 hM hP
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  refine ⟨T,hT,?_⟩
  intro a b ha hb I hCard hI
  obtain ⟨R,hR,hRC,hR2,hPay,hQuiet,hRes⟩:=reserve hp hq hpq (by omega :0<b+v q (G 2 T)+1) I hCard hI
  exact UniformNeutralShift.close hp hq hpq hp3 ha hb hg hGate hT0 hPstep hQstep hR hRC hR2 hPay hQuiet hRes

/-- Both p and q marked in the smaller-source layer give a donor bank
neutral at BOTH targets, without requiring a p/2 amplifier. -/
theorem self_two_markers {p q a b T:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hT:0<T)
    (hQuiet:¬q∣G p (a+v p (G q (b+v q (G 2 T)+1))+v p (G 2 T)+1))
    (I:Finset ℕ) (hCard:T-1≤I.card)
    (hI:∀t∈I,p*q∣t∧t∣a+v p (G q (b+v q (G 2 T)+1))+v p (G 2 T)+1):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let k:=v q (G 2 T)
  let j:=v p (G 2 T)
  let L:=a+v p (G q (b+k+1))+j+1
  have hL:0<L:=by omega
  have hq3:3≤q:=by omega
  obtain ⟨V,hVC,hV⟩:=marker_primes (s:=p) hp3 hq hq3 I (by
    intro t ht
    exact ⟨(dvd_mul_left q p).trans (hI t ht).1,(hI t ht).2,Nat.pos_of_dvd_of_pos (hI t ht).2 hL⟩)
  obtain ⟨hR,hRC,hR2,hRP,hRN,hRQ,hRB⟩:=ArbitraryCreditReserve.bank (c:=0) hp hq (Gpos p L hL) V (by
    intro r hr
    obtain ⟨hrP,hrQ,hrD,hrM,t,ht,ho⟩:=hV r hr
    let _ : Fact r.Prime:=⟨hrP⟩
    have hNZ:(p:ZMod r)≠0:=by
      intro h
      rw [h,orderOf_zero] at ho
      have hT0:=Nat.pos_of_dvd_of_pos (hI t ht).2 hL
      omega
    have hpd:=ZMod.orderOf_dvd_card_sub_one hNZ
    rw [ho] at hpd
    have hpm:p∣r-1:=(dvd_mul_right p q).trans ((hI t ht).1.trans hpd)
    exact ⟨hrP,by omega,by omega,by omega,hrD,Nat.factorization_eq_zero_of_not_dvd (neutral_of_marker hp3 hrP.pos hpm),neutral_of_marker hq3 hrP.pos hrM⟩)
  exact StableCreditReserve.paid_binary hp hq hpq hp3 ha hb hT hR hRC hR2
    (by simpa [L,k,j] using hRP : (∏r∈V,r)∣G p (a+v p (G q (b+k+1))+j+0+1))
    ((pow_dvd_pow 2 (by omega :T-1≤V.card)).trans hRB)
    (show v p (G 2 T)=j from rfl) (show v q (G 2 T)=k from rfl)
    (by simpa using hRN : v p (sig (∏r∈V,r))=0) hRQ (by simpa [k,j] using hQuiet)

/-- A q-only marker and low-credit squarefree layers work even when
a p marker would hit the q return gate. Both binary target charges
are allowed, including Wieferich primes and close prime pairs. -/
theorem self_squarefree_marker {p q a b T K:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hT:0<T) (hP:p∣G 2 T) (hQ:q∣G 2 T) (hK:T-1≤K)
    (hQuiet:¬q∣G p (a+v p (G q (b+v q (G 2 T)+1))+v p (G 2 T)+K+1))
    (I:Finset ℕ) (hCard:2*(T*p^K-1)≤I.card)
    (hI:∀d∈I,1<d∧Odd d∧Squarefree d∧d∣a+v p (G q (b+v q (G 2 T)+1))+v p (G 2 T)+K+1∧q∣d):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨V,hVC,hV⟩:=SquarefreeLayerStock.marker_stock hp hq hpq hp3 hQuiet I hI
  have hBound:T*p^K-1≤V.card:=by omega
  have hPow:T*p^(K-(V.filter (fun r=>v p (r+1)=1)).card)≤T*p^K:=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _))
  exact StableCreditReserve.low_stock hp hq hpq hp3 ha hb hT hP hQ hK hQuiet V (by omega) hV

#print axioms marker_primes
#print axioms reserve
#print axioms marker_source_strip
#print axioms self_two_markers
#print axioms self_squarefree_marker
end SourceMarkerReserve
