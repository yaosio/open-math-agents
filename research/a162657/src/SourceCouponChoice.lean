import AmplifierMarker
namespace SourceCouponChoice
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 8000000

/-- A single binary row and paid larger-source stock suffices whenever
the final p row is q-quiet. -/
theorem single {p q a b S R:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hR2:R.Coprime 2)
    (hPay:R∣G q (b+v q (G 2 S)+v q (sig R)+1))
    (hRes:2^(S-1)∣sig R)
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
  have hPaid:H∣G q (y+1)*sig R:=by
    have hh:=Nat.mul_dvd_mul hRes hPay
    simpa [H,y,k,t,mul_comm] using hh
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

/-- Two paid stocks with the same q-credit and different p-credit
modulo the q-return gate suffice with ONE binary row. -/
theorem choice {p q a b S R U c g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S) (_hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hR:0<R) (hU:0<U) (hRC:R.Coprime (p*q)) (hUC:U.Coprime (p*q))
    (hR2:R.Coprime 2) (hU2:U.Coprime 2)
    (hRP:R∣G q (b+v q (G 2 S)+c+1)) (hUP:U∣G q (b+v q (G 2 S)+c+1))
    (hRQ:v q (sig R)=c) (hUQ:v q (sig U)=c)
    (hRB:2^(S-1)∣sig R) (hUB:2^(S-1)∣sig U)
    (hDiff:v p (sig R)%g≠v p (sig U)%g):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let B:=b+v q (G 2 S)+c+1
  let X:=a+v p (G q B)+v p (G 2 S)+1
  by_cases hRbad:g∣a+v p (G q B)+v p (sig R)+v p (G 2 S)+1
  · have hUgood:¬g∣a+v p (G q B)+v p (sig U)+v p (G 2 S)+1:=by
      intro hUbad
      have h1: g∣X+v p (sig R):=by
        unfold X
        rwa [show a+v p (G q B)+v p (G 2 S)+1+v p (sig R)=a+v p (G q B)+v p (sig R)+v p (G 2 S)+1 by omega]
      have h2: g∣X+v p (sig U):=by
        unfold X
        rwa [show a+v p (G q B)+v p (G 2 S)+1+v p (sig U)=a+v p (G q B)+v p (sig U)+v p (G 2 S)+1 by omega]
      have he:Nat.ModEq g (X+v p (sig R)) (X+v p (sig U)):=
        (Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr h2).symm
      exact hDiff (Nat.ModEq.add_left_cancel' X he)
    exact single hp hq hpq hp3 ha hb hS hU hUC hU2 (by rwa [hUQ]) hUB
      (by rw [hUQ];exact fun h=>hUgood ((hGate _).mp h))
  · exact single hp hq hpq hp3 ha hb hS hR hRC hR2 (by rwa [hRQ]) hRB
      (by rw [hRQ];exact fun h=>hRbad ((hGate _).mp h))

/-- A q-neutral optional root with nonzero p-credit modulo the gate
replaces the expensive second binary length Sp. -/
theorem optional_root {p q a b S R r g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S) (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hR2:R.Coprime 2)
    (hPay:R∣G q (b+v q (G 2 S)+v q (sig R)+1)) (hRes:2^(S-1)∣sig R)
    (hr:r.Prime) (hr2:r≠2) (hrp:r≠p) (hrq:r≠q) (hrR:R.Coprime r)
    (hrPay:r∣G q (b+v q (G 2 S)+v q (sig R)+1))
    (hrQ:v q (r+1)=0) (hrP:¬g∣v p (r+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hRS:sig (R*r)=sig R*(r+1):=by rw [sigmul hrR,sigprime hr]
  have hRQ:v q (sig (R*r))=v q (sig R):=by rw [hRS,v_mul (sig_pos hR) (Nat.succ_pos _),hrQ,add_zero]
  have hRP:v p (sig (R*r))=v p (sig R)+v p (r+1):=by rw [hRS,v_mul (sig_pos hR) (Nat.succ_pos _)]
  have hDiff:v p (sig R)%g≠v p (sig (R*r))%g:=by
    intro h
    rw [hRP] at h
    have he:Nat.ModEq g (v p (sig R)+0) (v p (sig R)+v p (r+1)):=by simpa [Nat.ModEq] using h
    exact hrP (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (v p (sig R)) he).symm)
  exact choice hp hq hpq hp3 ha hb hS hg hGate hR (Nat.mul_pos hR hr.pos)
    hRC (hRC.mul_left (RootPairCoupon.root_coprime hp hq hr hrp hrq))
    hR2 (hR2.mul_left ((Nat.coprime_primes hr Nat.prime_two).mpr hr2))
    hPay (hrR.mul_dvd_of_dvd_of_dvd hPay hrPay) rfl hRQ hRes
    (by rw [hRS];exact dvd_mul_of_dvd_left hRes _) hDiff
/-- Adaptive q-credit with an optional p-credit coupon: one binary
row suffices, reducing K≥Tp−1 to K≥T−1 and the reserve factor p. -/
theorem optional_low_stock {p q a b T K r g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hT:0<T) (hP:p∣G 2 T) (hQ:q∣G 2 T)
    (hK:T-1≤K) (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hr:r.Prime) (hr2:r≠2) (hrp:r≠p) (hrq:r≠q)
    (hrPay:r∣G q (b+v q (G 2 T)+K+1)) (hrQ:v q (r+1)=0) (hrP:¬g∣v p (r+1))
    (V:Finset ℕ) (hrV:r∉V)
    (hCard:T*q^(K-(V.filter (fun r=>v q (r+1)=1)).card)-1≤V.card)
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
  by_cases hC:K≤U.card
  · obtain ⟨W,hWU,hWC⟩:=Finset.exists_subset_card_eq hC
    have hWV:W⊆V:=hWU.trans hUV
    obtain ⟨hR,hRC,hR2,hRP,hRN,hRB⟩:=AdaptiveLargerSource.bank hp hq hF W (fun r hr=>hV r (hWV hr))
    have hFilt:W.filter (fun r=>v q (r+1)=1)=W:=Finset.filter_eq_self.mpr (fun r hr=>(Finset.mem_filter.mp (hWU hr)).2)
    rw [hFilt,hWC] at hRN
    have hWr:(∏s∈W,s).Coprime r:=by
      apply Nat.Coprime.prod_left
      intro s hs
      exact (Nat.coprime_primes (hV s (hWV hs)).1 hr).mpr (fun he=>hrV (he ▸ hWV hs))
    exact optional_root hp hq hpq hp3 ha hb hT hg hGate hR hRC hR2 (by rwa [hRN])
      ((pow_dvd_pow 2 (by omega :T-1≤W.card)).trans hRB) hr hr2 hrp hrq hWr (by rwa [hRN]) hrQ hrP
  · let i:=K-U.card
    let S:=T*q^i
    have hS:0<S:=Nat.mul_pos hT (pow_pos hq.pos _)
    have hP':p∣G 2 S:=period_funding hP
    have hQ':q∣G 2 S:=period_funding hQ
    have hSi:S-1≤V.card:=hCard
    obtain ⟨hR,hRC,hR2,hRP,hRN,hRB⟩:=AdaptiveLargerSource.bank hp hq hF V hV
    have hVQ:v q (G 2 S)=k+i:=AdaptiveLargerSource.q_credit_steps hq hq3 hT hQ i
    have hEq:k+i+U.card=k+K:=by unfold i;omega
    have hPay':(∏r∈V,r)∣G q (b+v q (G 2 S)+v q (sig (∏r∈V,r))+1):=by
      rw [hVQ,hRN,show b+(k+i)+(V.filter (fun r=>v q (r+1)=1)).card+1=b+k+K+1 by change b+(k+i)+U.card+1=b+k+K+1;omega]
      exact hRP
    have hVr:(∏s∈V,s).Coprime r:=by
      apply Nat.Coprime.prod_left
      intro s hs
      exact (Nat.coprime_primes (hV s hs).1 hr).mpr (fun he=>hrV (he ▸ hs))
    have hrPay':r∣G q (b+v q (G 2 S)+v q (sig (∏s∈V,s))+1):=by
      rw [hVQ,hRN,show b+(k+i)+(V.filter (fun r=>v q (r+1)=1)).card+1=b+k+K+1 by change b+(k+i)+U.card+1=b+k+K+1;omega]
      exact hrPay
    exact optional_root hp hq hpq hp3 ha hb hS hg hGate hR hRC hR2 hPay'
      ((pow_dvd_pow 2 hSi).trans hRB) hr hr2 hrp hrq hVr hrPay' hrQ hrP

/-- Swap two paid odd primes with equal q-credit and different
p-credit residues. The base bank only needs to fund all but one
binary unit, since either odd prime supplies the last factor 2. -/
theorem swap_roots {p q a b S R r s c g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S) (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hR2:R.Coprime 2)
    (hPay:R∣G q (b+v q (G 2 S)+v q (sig R)+c+1))
    (hRes:2^(S-1)∣2*sig R)
    (hr:r.Prime) (hs:s.Prime) (hr2:r≠2) (hs2:s≠2)
    (hrp:r≠p) (hsp:s≠p) (hrq:r≠q) (hsq:s≠q) (hrR:R.Coprime r) (hsR:R.Coprime s)
    (hrPay:r∣G q (b+v q (G 2 S)+v q (sig R)+c+1))
    (hsPay:s∣G q (b+v q (G 2 S)+v q (sig R)+c+1))
    (hrQ:v q (r+1)=c) (hsQ:v q (s+1)=c)
    (hDiff:v p (r+1)%g≠v p (s+1)%g):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hRS:sig (R*r)=sig R*(r+1):=by rw [sigmul hrR,sigprime hr]
  have hSS:sig (R*s)=sig R*(s+1):=by rw [sigmul hsR,sigprime hs]
  have hRQ:v q (sig (R*r))=v q (sig R)+c:=by rw [hRS,v_mul (sig_pos hR) (Nat.succ_pos _),hrQ]
  have hSQ:v q (sig (R*s))=v q (sig R)+c:=by rw [hSS,v_mul (sig_pos hR) (Nat.succ_pos _),hsQ]
  have hRP:v p (sig (R*r))=v p (sig R)+v p (r+1):=by rw [hRS,v_mul (sig_pos hR) (Nat.succ_pos _)]
  have hSP:v p (sig (R*s))=v p (sig R)+v p (s+1):=by rw [hSS,v_mul (sig_pos hR) (Nat.succ_pos _)]
  have hNe:v p (sig (R*r))%g≠v p (sig (R*s))%g:=by
    intro hh
    rw [hRP,hSP] at hh
    exact hDiff (Nat.ModEq.add_left_cancel' (v p (sig R)) hh)
  have hRRes:2^(S-1)∣sig (R*r):=by
    obtain ⟨z,hz⟩:=RootPairCoupon.prime_even_sigma hr hr2
    rw [sigprime hr] at hz
    rw [hRS,hz,show sig R*(2*z)=(2*sig R)*z by ring]
    exact hRes.trans (dvd_mul_right _ _)
  have hSRes:2^(S-1)∣sig (R*s):=by
    obtain ⟨z,hz⟩:=RootPairCoupon.prime_even_sigma hs hs2
    rw [sigprime hs] at hz
    rw [hSS,hz,show sig R*(2*z)=(2*sig R)*z by ring]
    exact hRes.trans (dvd_mul_right _ _)
  exact choice hp hq hpq hp3 ha hb hS hg hGate (Nat.mul_pos hR hr.pos) (Nat.mul_pos hR hs.pos)
    (hRC.mul_left (RootPairCoupon.root_coprime hp hq hr hrp hrq))
    (hRC.mul_left (RootPairCoupon.root_coprime hp hq hs hsp hsq))
    (hR2.mul_left ((Nat.coprime_primes hr Nat.prime_two).mpr hr2))
    (hR2.mul_left ((Nat.coprime_primes hs Nat.prime_two).mpr hs2))
    (by rw [←Nat.add_assoc];exact hrR.mul_dvd_of_dvd_of_dvd hPay hrPay)
    (by rw [←Nat.add_assoc];exact hsR.mul_dvd_of_dvd_of_dvd hPay hsPay)
    hRQ hSQ hRRes hSRes hNe
/-- With K+1 unit roots and debt budget K, any two distinct receiver
credit residues suffice: swap precisely one selected root. -/
theorem unit_stock_variety {p q a b S K g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S) (hK:0<K) (hSize:S-1≤K)
    (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (V:Finset ℕ) (hCard:K+1≤V.card)
    (hV:∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣G q (b+v q (G 2 S)+K+1)∧v q (r+1)=1)
    (r s:ℕ) (hr:r∈V) (hs:s∈V) (hDiff:v p (r+1)%g≠v p (s+1)%g):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  have hrs:r≠s:=fun he=>hDiff (by rw [he])
  let W':=V.erase r |>.erase s
  have hs':s∈V.erase r:=Finset.mem_erase.mpr ⟨hrs.symm,hs⟩
  have hWC:K-1≤W'.card:=by
    unfold W'
    rw [Finset.card_erase_of_mem hs',Finset.card_erase_of_mem hr]
    omega
  obtain ⟨W,hW,hWC'⟩:=Finset.exists_subset_card_eq hWC
  have hWV:W⊆V:=hW.trans (Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _))
  have hWr:r∉W:=by
    intro h
    have he:=Finset.mem_erase.mp ((Finset.mem_erase.mp (hW h)).2)
    exact he.1 rfl
  have hWs:s∉W:=by
    intro h
    exact (Finset.mem_erase.mp (hW h)).1 rfl
  let F:=G q (b+v q (G 2 S)+K+1)
  have hF:0<F:=Gpos _ _ (by omega)
  obtain ⟨hR,hRC,hR2,hRP,hRN,hRB⟩:=AdaptiveLargerSource.bank hp hq hF W (by
    intro t ht
    obtain ⟨h1,h2,h3,h4,h5,h6⟩:=hV t (hWV ht)
    exact ⟨h1,h2,h3,h4,h5,by omega⟩)
  have hFilt:W.filter (fun r=>v q (r+1)=1)=W:=Finset.filter_eq_self.mpr (fun t ht=>(hV t (hWV ht)).2.2.2.2.2)
  rw [hFilt,hWC'] at hRN
  have hRr:(∏t∈W,t).Coprime r:=by
    apply Nat.Coprime.prod_left
    intro t ht
    exact (Nat.coprime_primes (hV t (hWV ht)).1 (hV r hr).1).mpr (fun he=>hWr (he ▸ ht))
  have hRs:(∏t∈W,t).Coprime s:=by
    apply Nat.Coprime.prod_left
    intro t ht
    exact (Nat.coprime_primes (hV t (hWV ht)).1 (hV s hs).1).mpr (fun he=>hWs (he ▸ ht))
  have hRes:2^(S-1)∣2*sig (∏t∈W,t):=by
    have hh:2^K∣2*sig (∏t∈W,t):=by
      rw [show K=(K-1)+1 by omega,pow_succ,mul_comm (2^(K-1))]
      exact Nat.mul_dvd_mul (dvd_refl _) (by simpa [hWC'] using hRB)
    exact (pow_dvd_pow 2 hSize).trans hh
  have hLen:b+v q (G 2 S)+v q (sig (∏t∈W,t))+1+1=b+v q (G 2 S)+K+1:=by omega
  obtain ⟨hrP,hr2,hrp,hrq,hrD,hrQ⟩:=hV r hr
  obtain ⟨hsP,hs2,hsp,hsq,hsD,hsQ⟩:=hV s hs
  exact swap_roots hp hq hpq hp3 ha hb hS hg hGate hR hRC hR2 (by rwa [hLen]) hRes
    hrP hsP hr2 hs2 hrp hsp hrq hsq hRr hRs (by rwa [hLen]) (by rwa [hLen]) hrQ hsQ hDiff

/-- A missing target with a sufficiently large unit-credit stock
forces ALL p-credit residues of those roots to agree. -/
theorem unit_stock_homogeneous {p q a b S K g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S) (hK:0<K) (hSize:S-1≤K)
    (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (V:Finset ℕ) (hCard:K+1≤V.card)
    (hV:∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣G q (b+v q (G 2 S)+K+1)∧v q (r+1)=1)
    (hNo:¬∃m:ℕ,0<m∧Den m=p^a*q^b):
    ∀r∈V,∀s∈V,v p (r+1)%g=v p (s+1)%g:=by
  intro r hr s hs
  by_contra h
  exact hNo (unit_stock_variety hp hq hpq hp3 ha hb hS hK hSize hg hGate V hCard hV r s hr hs h)
#print axioms unit_stock_variety
#print axioms unit_stock_homogeneous
#print axioms swap_roots
#print axioms optional_low_stock
#print axioms single
#print axioms choice
#print axioms optional_root
end SourceCouponChoice
