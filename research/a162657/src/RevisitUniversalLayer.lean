import RevisitForestRepair
import RevisitRankNeutral
namespace RevisitUniversalLayer
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 16000000

/-- A nontrivial residue other than ±1 entails a prime factor
whose residue is not ±1. This does not require primality of
the entire product or a distribution theorem. -/
theorem prime_factor_not_sign {q N:ℕ} (hq:q.Prime) (hN:0<N)
    (hSign:(N:ZMod q)≠1∧(N:ZMod q)≠ -1):
    ∃r:ℕ,r.Prime∧r∣N∧(r:ZMod q)≠1∧(r:ZMod q)≠ -1:=by
  let _ : Fact q.Prime := ⟨hq⟩
  induction N using Nat.strong_induction_on with
  | h N ih =>
    obtain ⟨r,hr,hrN⟩:=Nat.exists_prime_and_dvd (show N≠1 by intro h;subst N;exact hSign.1 (by norm_num))
    by_cases h:(r:ZMod q)=1∨(r:ZMod q)= -1
    · obtain ⟨M,hM⟩:=hrN
      have hM0:0<M:=by subst N;exact Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hN;omega)
      have hMlt:M<N:=by rw [hM];nlinarith [hr.two_le]
      have hNZ:(N:ZMod q)=(r:ZMod q)*(M:ZMod q):=by rw [hM,Nat.cast_mul]
      have hm:(M:ZMod q)≠1∧(M:ZMod q)≠ -1:=by
        constructor <;> intro hm <;> rcases h with h|h <;> rw [h,hm] at hNZ
        · exact hSign.1 (by simpa using hNZ)
        · exact hSign.2 (by simpa using hNZ)
        · exact hSign.2 (by simpa using hNZ)
        · exact hSign.1 (by simpa using hNZ)
      obtain ⟨s,hs,hsM,hs1,hs2⟩:=ih M hMlt hM0 hm
      exact ⟨s,hs,hsM.trans (hM ▸ dvd_mul_left _ _),hs1,hs2⟩
    · push_neg at h
      exact ⟨r,hr,hrN,h.1,h.2⟩

/-- Every activated odd-p layer supplies at least one odd
prime neutral at the source q, as long as p is not ±1 mod q.
The proof is an exact product-residue argument, not quadratic
reciprocity or a primitive-prime distribution assumption. -/
theorem one_layer {p q D i:ℕ} (hp:p.Prime) (hq:q.Prime) (hp3:3≤p)
    (hD:0<D) (hAct:(q:ZMod p)^D=1)
    (hSign:(p:ZMod q)≠1∧(p:ZMod q)≠ -1):
    ∃r:ℕ,r.Prime∧r≠2∧r≠q∧r≠p∧
      r∣G (q^(D*p^i)) p∧orderOf ((q:ZMod r)^D)=p^(i+1)∧¬q∣r+1:=by
  let _ : Fact q.Prime := ⟨hq⟩
  let X:=q^(D*p^i)
  have hx:1<X:=one_lt_pow₀ hq.one_lt (Nat.mul_pos hD (pow_pos hp.pos _)).ne'
  have hX:(X:ZMod p)=1:=by push_cast [X];rw [pow_mul,hAct,one_pow]
  have hXM:X%p=1:=by
    have h: X%p=1%p:=(ZMod.natCast_eq_natCast_iff X 1 p).mp (by simpa using hX)
    exact h.trans (Nat.mod_eq_of_lt hp.one_lt)
  have hPx:p∣X-1:=by
    apply (Nat.modEq_iff_dvd' hx.le).mp
    exact (show X≡1 [MOD p] by change X%p=1%p;rw [hXM,Nat.mod_eq_of_lt hp.one_lt]).symm
  have hNp:¬p∣X:=by intro h;have h0:=Nat.mod_eq_zero_of_dvd h;omega
  have hCarry:=lte_pow_sub_one hp (hp.odd_of_ne_two (by omega)) hx hPx hNp hp.pos.ne'
  rw [←G_sub_one X p hx.le] at hCarry
  change v p ((X-1)*G X p)=v p (X-1)+v p p at hCarry
  rw [v_mul (by omega:0<X-1) (Gpos _ _ hp.pos),show v p p=1 from hp.factorization_self] at hCarry
  have hVal:v p (G X p)=1:=by omega
  have hDiv:p∣G X p:=Nat.dvd_of_mod_eq_zero (by rw [G_mod_one hp.one_lt hXM,Nat.mod_self])
  obtain ⟨N,hN⟩:=hDiv
  have hN0:0<N:=by
    have hG:=Gpos X p hp.pos
    by_contra! h;rw [show N=0 by omega,mul_zero] at hN;omega
  have hNnot:¬p∣N:=by
    intro h
    have hh:0<v p N:=hp.factorization_pos_of_dvd hN0.ne' h
    rw [hN,v_mul hp.pos hN0,show v p p=1 from hp.factorization_self] at hVal
    omega
  have hXq:(X:ZMod q)=0:=by
    push_cast [X];simp [zero_pow (Nat.mul_pos hD (pow_pos hp.pos _)).ne']
  have hGq:(G X p:ZMod q)=1:=by
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hp.pos.ne'
    rw [hk,G,Finset.sum_range_succ]
    -- sum of powers of zero: only index zero is nonzero
    push_cast
    rw [hXq]
    have hk0:k≠0:=by omega
    simp [hk0]
  have hEq:(p:ZMod q)*(N:ZMod q)=1:=by rw [←Nat.cast_mul,←hN,hGq]
  have hNS:(N:ZMod q)≠1∧(N:ZMod q)≠ -1:=by
    constructor <;> intro h <;> rw [h] at hEq
    · exact hSign.1 (by simpa using hEq)
    · apply hSign.2
      simpa using congrArg Neg.neg (by simpa using hEq : -(p:ZMod q)=1)
  obtain ⟨r,hr,hrN,hrS,hrS'⟩:=prime_factor_not_sign hq hN0 hNS
  have hrF:r∣G X p:=hrN.trans (hN ▸ dvd_mul_left _ _)
  have hrp:r≠p:=fun h=>hNnot (h ▸ hrN)
  have hrq:r≠q:=by intro h;subst r;have hz: (G X p:ZMod q)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hrF;rw [hGq] at hz;exact one_ne_zero hz
  have hNotOne:(X:ZMod r)≠1:=by
    intro h
    have hm0:X%r=1%r:=(ZMod.natCast_eq_natCast_iff X 1 r).mp (by simpa using h)
    have hm:X%r=1:=hm0.trans (Nat.mod_eq_of_lt hr.one_lt)
    have hz:=Nat.mod_eq_zero_of_dvd hrF
    rw [G_mod_one hr.one_lt hm] at hz
    exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp (Nat.dvd_of_mod_eq_zero hz))
  let _ : Fact r.Prime := ⟨hr⟩
  have hXp:(X:ZMod r)^p=1:=by
    have hD:r∣X^p-1:=by rw [←G_sub_one X p hx.le];exact dvd_mul_of_dvd_right hrF _
    have hZ:((X^p-1:ℕ):ZMod r)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hD
    push_cast [Nat.cast_sub (Nat.one_le_pow _ _ hx.le)] at hZ
    exact sub_eq_zero.mp hZ
  have hOrd:orderOf (X:ZMod r)=p:=by
    apply orderOf_eq_of_pow_and_pow_div_prime hp.pos hXp
    intro s hs hsp
    have h:s=p:=(Nat.prime_dvd_prime_iff_eq hs hp).mp hsp
    subst s
    simpa [Nat.div_self hp.pos] using hNotOne
  have hnz:(X:ZMod r)≠0:=by intro h;rw [h,zero_pow hp.pos.ne'] at hXp;exact zero_ne_one hXp
  have hP:=ZMod.orderOf_dvd_card_sub_one hnz
  rw [hOrd] at hP
  have hr2:r≠2:=by intro h;subst r;have hh:=Nat.le_of_dvd (by decide:0<2-1) hP;omega
  have hQuiet:¬q∣r+1:=by
    intro h
    have hz:((r+1:ℕ):ZMod q)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at hz
    exact hrS' (eq_neg_of_add_eq_zero_left hz)
  have hBaseEq:((q:ZMod r)^D)^(p^i)=(X:ZMod r):=by push_cast [X];rw [pow_mul]
  have hBOrd:orderOf ((q:ZMod r)^D)=p^(i+1):=by
    apply orderOf_eq_of_pow_and_pow_div_prime (pow_pos hp.pos _) (by rw [pow_succ,pow_mul,hBaseEq];exact hXp)
    intro s hs hsD
    have h:s=p:=(Nat.prime_dvd_prime_iff_eq hs hp).mp (hs.dvd_of_dvd_pow hsD)
    subst s
    rw [pow_succ,Nat.mul_div_cancel _ hp.pos,hBaseEq]
    exact hNotOne
  exact ⟨r,hr,hr2,hrq,hrp,hrF,hBOrd,hQuiet⟩

#print axioms one_layer
end RevisitUniversalLayer

namespace RevisitUniversalLayer
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid

/-- A full p-adic tower in a source row yields one neutral
helper for each layer, independent of q mod 4 and of parity
of the source length. All stock at the source prime is avoided. -/
theorem layer_bank {p q D E B:ℕ} (hp:p.Prime) (hq:q.Prime) (hp3:3≤p)
    (hD:0<D) (hAct:(q:ZMod p)^D=1)
    (hSign:(p:ZMod q)≠1∧(p:ZMod q)≠ -1)
    (hB:0<B) (hLayer:D*p^E∣B):
    ∃R:ℕ,0<R∧R.Coprime (p*q)∧R.Coprime 2∧R∣G q B∧
      v p (sig R)=0∧v q (sig R)=0∧2^E∣sig R:=by
  classical
  let r (i:ℕ):ℕ:=Classical.choose (one_layer hp hq hp3 hD (i:=i) hAct hSign)
  have hr (i:ℕ): (r i).Prime∧r i≠2∧r i≠q∧r i≠p∧
      r i∣G (q^(D*p^i)) p∧orderOf ((q:ZMod (r i))^D)=p^(i+1)∧¬q∣r i+1:=
    Classical.choose_spec (one_layer hp hq hp3 hD (i:=i) hAct hSign)
  have hInj:Set.InjOn r ↑(range E):=by
    intro i hi j hj he
    have h1:=(hr i).2.2.2.2.2.1
    have h2:=(hr j).2.2.2.2.2.1
    rw [he] at h1
    have hh:=Nat.pow_right_injective hp.one_lt (h1.symm.trans h2)
    omega
  let S:=(range E).image r
  have hCard:S.card=E:=by unfold S;rw [card_image_of_injOn hInj,card_range]
  obtain ⟨hR,hRC,hR2,hPay,hP,hQ,hRes⟩:=ArbitraryCreditReserve.bank (p:=p) (q:=q) (F:=G q B) (c:=0)
    hp hq (Gpos _ _ hB) S (by
      intro s hs
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hs
      obtain ⟨hR,hR2,hRq,hRp,hFund,hOrd,hQuiet⟩:=hr i
      let _ : Fact (r i).Prime:=⟨hR⟩
      have hNZ:((q:ZMod (r i))^D)≠0:=by
        intro h;rw [h,orderOf_zero] at hOrd;have :=pow_pos hp.pos (i+1);omega
      have hOrder:=ZMod.orderOf_dvd_card_sub_one hNZ
      rw [hOrd] at hOrder
      have hPD:p∣r i-1:=(dvd_pow_self _ (by omega)).trans hOrder
      have hPN:¬p∣r i+1:=by
        intro h
        have hh:=Nat.dvd_sub h hPD
        rw [show r i+1-(r i-1)=2 by have:=hR.two_le;omega] at hh
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hh
      have hLayer':D*p^(i+1)∣B:=(Nat.mul_dvd_mul_left D (pow_dvd_pow _ (by simpa using mem_range.mp hi))).trans hLayer
      obtain ⟨k,hk⟩:=hLayer'
      have hDvd:r i∣G q (D*p^(i+1)):=by
        rw [pow_succ,←mul_assoc,G_times]
        exact dvd_mul_of_dvd_right hFund _
      have hDvd':r i∣G q B:=by rw [hk,G_times];exact hDvd.trans (dvd_mul_right _ _)
      exact ⟨hR,hR2,hRp,hRq,hDvd',Nat.factorization_eq_zero_of_not_dvd hPN,hQuiet⟩)
  refine ⟨_,hR,hRC,hR2,hPay,?_,hQ,?_⟩
  · simpa using hP
  · rwa [hCard] at hRes

theorem layer_repair {p q a b D E L:ℕ} (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (hp3:3≤p) (hq3:3≤q) (ha:0<a) (hb:0<b) (hD:0<D) (hL:0<L)
    (hAct:(q:ZMod p)^D=1) (hSign:(p:ZMod q)≠1∧(p:ZMod q)≠ -1)
    (hLayer:D*p^E∣b+1) (hBudget:L-1≤E+v 2 (G q (b+1)))
    (hBinaryQuiet:¬q∣G 2 L)
    (hTargetQuiet:¬q∣G p (a+v p (G q (b+1))+v p (G 2 L)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨R,hR,hRC,hR2,hRP,hRV,hRQ,hR2pay⟩:=layer_bank hp hq hp3 hD hAct hSign (by omega:0<b+1) hLayer
  have hF:0<G q (b+1):=Gpos _ _ (by omega)
  have hBin:2^(L-1)∣G q (b+1)*sig R:=by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_pos hF (sig_pos hR)).ne').mpr
    change L-1≤v 2 (G q (b+1)*sig R)
    rw [v_mul hF (sig_pos hR)]
    have hk:E≤v 2 (sig R):=(Nat.prime_two.pow_dvd_iff_le_factorization (sig_pos hR).ne').mp hR2pay
    omega
  exact RevisitForestRepair.source_bank_repair hp hq hne hp3 hq3 ha hb hL hR hRC hR2
    (dvd_mul_of_dvd_left hRP _) hBin hRQ hBinaryQuiet (by simpa [hRV] using hTargetQuiet)

theorem layer_bank_from {p q D I E B H:ℕ} (hp:p.Prime) (hq:q.Prime) (hp3:3≤p)
    (hD:0<D) (hAct:(q:ZMod p)^D=1)
    (hSign:(p:ZMod q)≠1∧(p:ZMod q)≠ -1)
    (hB:0<B) (hLayer:D*p^(I+E)∣B)
    (hBound:∀s:ℕ,s.Prime→s∣H→s≤p^(I+1)):
    ∃R:ℕ,0<R∧R.Coprime (p*q)∧R.Coprime 2∧R∣G q B∧
      v p (sig R)=0∧v q (sig R)=0∧2^E∣sig R∧R.Coprime H:=by
  classical
  let r (i:ℕ):ℕ:=Classical.choose (one_layer hp hq hp3 hD (i:=I+i) hAct hSign)
  have hr (i:ℕ): (r i).Prime∧r i≠2∧r i≠q∧r i≠p∧
      r i∣G (q^(D*p^(I+i))) p∧orderOf ((q:ZMod (r i))^D)=p^(I+i+1)∧¬q∣r i+1:=
    Classical.choose_spec (one_layer hp hq hp3 hD (i:=I+i) hAct hSign)
  have hInj:Set.InjOn r ↑(range E):=by
    intro i hi j hj he
    have h1:=(hr i).2.2.2.2.2.1
    have h2:=(hr j).2.2.2.2.2.1
    rw [he] at h1
    have hh:=Nat.pow_right_injective hp.one_lt (h1.symm.trans h2)
    omega
  let S:=(range E).image r
  have hCard:S.card=E:=by unfold S;rw [card_image_of_injOn hInj,card_range]
  obtain ⟨hR,hRC,hR2,hPay,hP,hQ,hRes⟩:=ArbitraryCreditReserve.bank (p:=p) (q:=q) (F:=G q B) (c:=0)
    hp hq (Gpos _ _ hB) S (by
      intro s hs
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hs
      obtain ⟨hR,hR2,hRq,hRp,hFund,hOrd,hQuiet⟩:=hr i
      let _ : Fact (r i).Prime:=⟨hR⟩
      have hNZ:((q:ZMod (r i))^D)≠0:=by
        intro h;rw [h,orderOf_zero] at hOrd;have :=pow_pos hp.pos (I+i+1);omega
      have hOrder:=ZMod.orderOf_dvd_card_sub_one hNZ
      rw [hOrd] at hOrder
      have hPD:p∣r i-1:=(dvd_pow_self _ (by omega)).trans hOrder
      have hPN:¬p∣r i+1:=by
        intro h
        have hh:=Nat.dvd_sub h hPD
        rw [show r i+1-(r i-1)=2 by have:=hR.two_le;omega] at hh
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hh
      have hLayer':D*p^(I+i+1)∣B:=(Nat.mul_dvd_mul_left D (pow_dvd_pow _ (by have :=mem_range.mp hi;omega))).trans hLayer
      obtain ⟨k,hk⟩:=hLayer'
      have hDvd:r i∣G q (D*p^(I+i+1)):=by
        rw [pow_succ,←mul_assoc,G_times]
        exact dvd_mul_of_dvd_right hFund _
      have hDvd':r i∣G q B:=by rw [hk,G_times];exact hDvd.trans (dvd_mul_right _ _)
      exact ⟨hR,hR2,hRp,hRq,hDvd',Nat.factorization_eq_zero_of_not_dvd hPN,hQuiet⟩)
  have hC:(∏r∈S,r).Coprime H:=by
    apply Nat.Coprime.prod_left
    intro s hs
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hs
    obtain ⟨hR,hR2,hRq,hRp,hFund,hOrd,hQuiet⟩:=hr i
    apply (hR.coprime_iff_not_dvd).mpr
    intro hBad
    let _ : Fact (r i).Prime:=⟨hR⟩
    have hNZ:((q:ZMod (r i))^D)≠0:=by
      intro h;rw [h,orderOf_zero] at hOrd;have :=pow_pos hp.pos (I+i+1);omega
    have hOrder:=ZMod.orderOf_dvd_card_sub_one hNZ
    rw [hOrd] at hOrder
    have hSmall:p^(I+i+1)≤r i-1:=Nat.le_of_dvd (show 0<r i-1 by have:=hR.two_le;omega) hOrder
    have hLarge:=Nat.pow_le_pow_right hp.pos (show I+1≤I+i+1 by omega)
    have hB:r i≤p^(I+1):=hBound (r i) hR hBad
    have hTwo:=hR.two_le
    omega
  refine ⟨_,hR,hRC,hR2,hPay,?_,hQ,?_,hC⟩
  · simpa using hP
  · rwa [hCard] at hRes

#print axioms layer_bank_from
end RevisitUniversalLayer

namespace RevisitUniversalLayer
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid

/-- Pool arbitrary paid low-rank bank with high neutral layers.
The lower order bound guarantees disjointness without factoring
any of the large cyclotomic layers. -/
theorem pooled_layer_repair {p q a b D I E L H:ℕ} (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (hp3:3≤p) (hq3:3≤q) (ha:0<a) (hb:0<b) (hD:0<D) (hL:0<L)
    (hAct:(q:ZMod p)^D=1) (hSign:(p:ZMod q)≠1∧(p:ZMod q)≠ -1)
    (hLayer:D*p^(I+E)∣b+1) (hH:0<H) (hHC:H.Coprime (p*q)) (hH2:H.Coprime 2)
    (hBound:∀s:ℕ,s.Prime→s∣H→s≤p^(I+1))
    (hPay:H∣G q (b+1)*sig H) (hQuiet:v q (sig H)=0)
    (hBudget:L-1≤E+v 2 (G q (b+1))+v 2 (sig H))
    (hBinaryQuiet:¬q∣G 2 L)
    (hTargetQuiet:¬q∣G p (a+v p (G q (b+1))+v p (sig H)+v p (G 2 L)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨R,hR,hRC,hR2,hRP,hRV,hRQ,hR2pay,hC⟩:=layer_bank_from hp hq hp3 hD hAct hSign
    (by omega:0<b+1) hLayer hBound
  have hSig:sig (R*H)=sig R*sig H:=sigmul hC
  have hRH:0<R*H:=Nat.mul_pos hR hH
  have hF:0<G q (b+1):=Gpos _ _ (by omega)
  have hPaid:R*H∣G q (b+1)*sig (R*H):=by
    rw [hSig]
    have h1:R∣G q (b+1)*sig H:=dvd_mul_of_dvd_left hRP _
    have h2:=hC.mul_dvd_of_dvd_of_dvd h1 hPay
    exact h2.trans (by rw [show G q (b+1)*(sig R*sig H)=(G q (b+1)*sig H)*sig R by ring];exact dvd_mul_right _ _)
  have hBin:2^(L-1)∣G q (b+1)*sig (R*H):=by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_pos hF (sig_pos hRH)).ne').mpr
    change L-1≤v 2 (G q (b+1)*sig (R*H))
    rw [hSig,v_mul hF (Nat.mul_pos (sig_pos hR) (sig_pos hH)),v_mul (sig_pos hR) (sig_pos hH)]
    have hk:E≤v 2 (sig R):=(Nat.prime_two.pow_dvd_iff_le_factorization (sig_pos hR).ne').mp hR2pay
    omega
  have hQ:v q (sig (R*H))=0:=by rw [hSig,v_mul (sig_pos hR) (sig_pos hH),hRQ,hQuiet]
  have hP:v p (sig (R*H))=v p (sig H):=by rw [hSig,v_mul (sig_pos hR) (sig_pos hH),hRV,zero_add]
  exact RevisitForestRepair.source_bank_repair hp hq hne hp3 hq3 ha hb hL hRH (hRC.mul_left hHC)
    (hR2.mul_left hH2) hPaid hBin hQ hBinaryQuiet (by simpa [hP] using hTargetQuiet)

#print axioms pooled_layer_repair
end RevisitUniversalLayer
