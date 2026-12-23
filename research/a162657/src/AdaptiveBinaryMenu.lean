import SourceCouponChoice
namespace AdaptiveBinaryMenu
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 8000000

/-- Two arbitrary binary rows, not necessarily S and Sp, with the
same q-credit and different p-credit modulo the return gate. -/
theorem two_rows {p q a b S U R g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S) (hU:0<U) (_hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hSame:v q (G 2 S)=v q (G 2 U)) (hDiff:v p (G 2 S)%g≠v p (G 2 U)%g)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hR2:R.Coprime 2)
    (hPay:R∣G q (b+v q (G 2 S)+v q (sig R)+1))
    (hRes:2^(max S U-1)∣sig R):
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
    exact SourceCouponChoice.single hp hq hpq hp3 ha hb hU hR hRC hR2 (by rwa [←hSame]) hResU
      (by rw [←hSame];exact fun h=>hGood ((hGate _).mp h))
  · exact SourceCouponChoice.single hp hq hpq hp3 ha hb hS hR hRC hR2 hPay hResS
      (fun h=>hBad ((hGate _).mp h))

/-- Multiplying a binary length by powers of q>p never changes its
p-credit, even when the initial row is p-inactive. -/
theorem p_stable {p q T:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hT:0<T) (i:ℕ):v p (G 2 (T*q^i))=v p (G 2 T):=by
  by_cases hP:p∣G 2 T
  · have hEq:=G_sub_one 2 T (by decide)
    have hD:p∣2^T-1:=by simpa [←hEq] using hP
    have hx:2^T%p=1:=(mod_one_iff_dvd_sub_one hp.one_lt (pow_pos (by decide :0<2) _)).mpr hD
    have hC:p.Coprime q:=(Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)
    have hh:=fixed_p_charge (t:=i+1) hp hq hC (by decide :0<2) hT hx
    simpa using hh
  · obtain ⟨d,hd,hGate⟩:=OneCarrierWindow.exact_gate Nat.prime_two hp (by omega :2≠p)
    have hFermat:=natural_fermat hp (by decide :0<2)
      (fun h=>(not_le_of_gt (by omega :2<p)) (Nat.le_of_dvd (by decide :0<2) h))
    have hEq:=G_sub_one 2 (p-1) (by decide)
    simp only [Nat.reduceSubDiff,one_mul] at hEq
    have hD:d∣p-1:=(hGate _).mp (by simpa [hEq] using hFermat)
    have hdle:=Nat.le_of_dvd (by omega :0<p-1) hD
    have hC:d.Coprime q:=(hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega :0<d) (by omega))).symm
    have hQuiet:¬p∣G 2 (T*q^i):=by
      intro h
      have hD':d∣T*q^i:=(hGate _).mp h
      have hCT:d.Coprime (q^i):=hC.pow_right _
      exact hP ((hGate _).mpr (hCT.dvd_of_dvd_mul_right hD'))
    rw [show v p (G 2 (T*q^i))=0 from Nat.factorization_eq_zero_of_not_dvd hQuiet,
      show v p (G 2 T)=0 from Nat.factorization_eq_zero_of_not_dvd hP]

/-- Multiplying any two q-active binary rows by q^i keeps their
receiver residues unchanged and advances their common q-credit. -/
theorem menu_steps {p q T U:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hT:0<T) (hU:0<U) (hTQ:q∣G 2 T) (hUQ:q∣G 2 U)
    (hSame:v q (G 2 T)=v q (G 2 U)) (i:ℕ):
    v q (G 2 (T*q^i))=v q (G 2 T)+i ∧
    v q (G 2 (U*q^i))=v q (G 2 T)+i ∧
    v p (G 2 (T*q^i))=v p (G 2 T)∧v p (G 2 (U*q^i))=v p (G 2 U):=by
  have hq3:3≤q:=by omega
  refine ⟨AdaptiveLargerSource.q_credit_steps hq hq3 hT hTQ i,?_,p_stable hp hq hpq hp3 hT i,p_stable hp hq hpq hp3 hU i⟩
  rw [AdaptiveLargerSource.q_credit_steps hq hq3 hU hUQ i,hSame]

/-- Adaptive larger-source credit with any two-row binary menu,
rather than forcing both rows to use active p return levels. -/
theorem low_stock {p q a b T U K g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hT:0<T) (hU:0<U) (hTQ:q∣G 2 T) (hUQ:q∣G 2 U)
    (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l) (hSame:v q (G 2 T)=v q (G 2 U))
    (hDiff:v p (G 2 T)%g≠v p (G 2 U)%g)
    (hK:max T U-1≤K)
    (V:Finset ℕ)
    (hCard:max T U*q^(K-(V.filter (fun r=>v q (r+1)=1)).card)-1≤V.card)
    (hV:∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣G q (b+v q (G 2 T)+K+1)∧v q (r+1)≤1):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  let k:=v q (G 2 T)
  let B:=b+k+K+1
  let F:=G q B
  have hF:0<F:=Gpos _ _ (by omega)
  let C:=V.filter (fun r=>v q (r+1)=1)
  have hUV:C⊆V:=Finset.filter_subset _ _
  have hq3:3≤q:=by omega
  by_cases hC:K≤C.card
  · obtain ⟨W,hWU,hWC⟩:=Finset.exists_subset_card_eq hC
    have hWV:W⊆V:=hWU.trans hUV
    obtain ⟨hR,hRC,hR2,hRP,hRN,hRB⟩:=AdaptiveLargerSource.bank hp hq hF W (fun r hr=>hV r (hWV hr))
    have hFilt:W.filter (fun r=>v q (r+1)=1)=W:=Finset.filter_eq_self.mpr (fun r hr=>(Finset.mem_filter.mp (hWU hr)).2)
    rw [hFilt,hWC] at hRN
    exact two_rows hp hq hpq hp3 ha hb hT hU hg hGate hSame hDiff hR hRC hR2
      (by rwa [hRN]) ((pow_dvd_pow 2 (by omega :max T U-1≤W.card)).trans hRB)
  · let i:=K-C.card
    let S:=T*q^i
    have hS:0<S:=Nat.mul_pos hT (pow_pos hq.pos _)
    let S':=U*q^i
    have hS':0<S':=Nat.mul_pos hU (pow_pos hq.pos _)
    have hSi:max S S'-1≤V.card:=by
      have hM:max S S'≤max T U*q^i:=max_le (Nat.mul_le_mul_right _ (le_max_left _ _)) (Nat.mul_le_mul_right _ (le_max_right _ _))
      exact (Nat.sub_le_sub_right hM _).trans hCard
    obtain ⟨hR,hRC,hR2,hRP,hRN,hRB⟩:=AdaptiveLargerSource.bank hp hq hF V hV
    obtain ⟨hVS,hVS',hVP,hVP'⟩:=menu_steps hp hq hpq hp3 hT hU hTQ hUQ hSame i
    have hVQ:v q (G 2 S)=k+i:=hVS
    have hEq:k+i+C.card=k+K:=by unfold i;omega
    have hPay':(∏r∈V,r)∣G q (b+v q (G 2 S)+v q (sig (∏r∈V,r))+1):=by
      rw [hVQ,hRN,show b+(k+i)+(V.filter (fun r=>v q (r+1)=1)).card+1=b+k+K+1 by change b+(k+i)+C.card+1=b+k+K+1;omega]
      exact hRP
    exact two_rows hp hq hpq hp3 ha hb hS hS' hg hGate (hVS.trans hVS'.symm)
      (by rw [show S=T*q^i from rfl,show S'=U*q^i from rfl,hVP,hVP'];exact hDiff)
      hR hRC hR2 hPay' ((pow_dvd_pow 2 hSi).trans hRB)

/-- The q-credit stays fixed under multiplying a q-active binary
length by any positive factor coprime to q. -/
theorem q_credit_mul {q T M:ℕ} (hq:q.Prime) (hT:0<T) (hM:0<M)
    (hQ:q∣G 2 T) (hN:¬q∣M):v q (G 2 (T*M))=v q (G 2 T):=by
  have hEq:=G_sub_one 2 T (by decide)
  have hD:q∣2^T-1:=by simpa [←hEq] using hQ
  have hx:2^T%q=1:=(mod_one_iff_dvd_sub_one hq.one_lt (pow_pos (by decide :0<2) _)).mpr hD
  have hQuiet:¬q∣G (2^T) M:=by
    intro h
    have hm:=Nat.mod_eq_zero_of_dvd h
    rw [G_mod_one hq.one_lt hx] at hm
    exact hN (Nat.dvd_of_mod_eq_zero hm)
  rw [G_times,v_mul (Gpos _ _ hT) (Gpos _ _ hM),show v q (G (2^T) M)=0 from Nat.factorization_eq_zero_of_not_dvd hQuiet,add_zero]

theorem succ_residue_ne {g j:ℕ} (hg:2≤g):j%g≠(j+1)%g:=by
  intro h
  have he:Nat.ModEq g (j+0) (j+1):=by simpa [Nat.ModEq] using h
  have hD:g∣1:=Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' j he).symm
  exact (Nat.not_dvd_of_pos_of_lt (by decide :0<1) (by omega)) hD

/-- Start from a q-return T and multiplier M coprime to q such that TM is a p-return (e.g. ratio of the lcm of minimal orders to the q-return). If T is already p-active, use T and Tp;
otherwise try T and TM, activating p only in the second row.
Only if the newly activated credit is a multiple of the q return
gate must we fall back to TM and TMp. -/
theorem make_menu {p q T M g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hT:0<T) (hM:0<M) (hQ:q∣G 2 T) (hP:p∣G 2 (T*M)) (hN:¬q∣M) (hg:2≤g):
    ∃S U:ℕ,0<S∧0<U∧q∣G 2 S∧q∣G 2 U∧
      v q (G 2 S)=v q (G 2 U)∧v p (G 2 S)%g≠v p (G 2 U)%g∧
      ((S=T∧U=T*p)∨(S=T∧U=T*M)∨(S=T*M∧U=T*M*p)):=by
  by_cases hActive:p∣G 2 T
  · exact ⟨T,T*p,hT,Nat.mul_pos hT hp.pos,hQ,period_funding hQ,
      (UniversalBinaryShift.q_step hp hq hpq hp3 hT hQ).symm,
      by rw [UniversalBinaryShift.p_step hp hp3 hT hActive];exact succ_residue_ne hg,
      Or.inl ⟨rfl,rfl⟩⟩
  · have hP':p∣G 2 (T*M):=hP
    have hQ':q∣G 2 (T*M):=period_funding hQ
    have hTM:0<T*M:=Nat.mul_pos hT hM
    have hP0:v p (G 2 T)=0:=Nat.factorization_eq_zero_of_not_dvd hActive
    by_cases hNew:g∣v p (G 2 (T*M))
    · exact ⟨T*M,T*M*p,hTM,Nat.mul_pos hTM hp.pos,hQ',period_funding hQ',
        (UniversalBinaryShift.q_step hp hq hpq hp3 hTM hQ').symm,
        by rw [UniversalBinaryShift.p_step hp hp3 hTM hP'];exact succ_residue_ne hg,
        Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    · refine ⟨T,T*M,hT,hTM,hQ,hQ',(q_credit_mul hq hT hM hQ hN).symm,?_,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
      rw [hP0,Nat.zero_mod]
      exact fun hh=>hNew (Nat.dvd_of_mod_eq_zero hh.symm)

/-- Squarefree-layer supply with optimized binary menu: threshold uses
the maximum of the two actual lengths, not necessarily Tp. -/
theorem squarefree_source_strip {p q b T U K g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hb:0<b) (hT:0<T) (hU:0<U) (hTQ:q∣G 2 T) (hUQ:q∣G 2 U)
    (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l) (hSame:v q (G 2 T)=v q (G 2 U))
    (hDiff:v p (G 2 T)%g≠v p (G 2 U)%g) (hK:max T U-1≤K)
    (I:Finset ℕ) (hCard:2*(max T U*q^K)≤I.card)
    (hI:∀d∈I,1<d∧Odd d∧Squarefree d∧d∣b+v q (G 2 T)+K+1):
    ∀a:ℕ,0<a→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  have hq3:3≤q:=by omega
  obtain ⟨V,hVC,hV⟩:=SquarefreeLayerStock.roots hq hq3 I hI
  let W:=V.erase p
  have hWC:max T U*q^K-1≤W.card:=by
    unfold W
    by_cases h:p∈V
    · rw [Finset.card_erase_of_mem h];omega
    · rw [Finset.erase_eq_of_notMem h];omega
  have hBound:max T U*q^(K-(W.filter (fun r=>v q (r+1)=1)).card)≤max T U*q^K:=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.pos (Nat.sub_le _ _))
  intro a ha
  exact low_stock hp hq hpq hp3 ha hb hT hU hTQ hUQ hg hGate hSame hDiff hK W (by omega) (by
    intro r hr
    have hrp: r≠p:=(Finset.mem_erase.mp hr).1
    obtain ⟨hP,h2,hq',hD,hV,_⟩:=hV r (Finset.mem_erase.mp hr).2
    exact ⟨hP,h2,hrp,hq',hD,hV⟩)

#print axioms squarefree_source_strip
#print axioms make_menu
#print axioms low_stock
#print axioms two_rows
#print axioms p_stable
#print axioms menu_steps
end AdaptiveBinaryMenu
