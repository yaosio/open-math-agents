import ArbitraryCreditReserve
import CompositeNeutralReserve
import UniversalBinaryShift
import RevisitParityDonor
namespace RevisitHighCarryRepair
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 14000000

/-- High p-adic layers in an actual q-row provide a binary
reserve neutral at BOTH targets. Choose primitive orders
2*p^(i+1): their primes are 1 mod p, hence p-neutral, and
quadratic reciprocity supplies q-neutrality for q=3 mod 4.
Unlike an arbitrary donor menu, no layer is spoiled by p. -/
theorem neutral_p_layers {p q B E:ℕ} (hp:p.Prime) (hq:q.Prime) (hp3:3≤p) (hq4:q%4=3)
    (hB:0<B) (hLayer:2*p^E∣B):
    ∃R:ℕ,0<R∧R.Coprime (p*q)∧R.Coprime 2∧R∣G q B∧
      v p (sig R)=0∧v q (sig R)=0∧2^E∣sig R:=by
  classical
  have hpO:Odd p:=hp.odd_of_ne_two (by omega)
  have ex (i:ℕ):∃r:ℕ,r.Prime∧r≠2∧r≠q∧orderOf (q:ZMod r)=2*p^(i+1):=
    PrimitiveLayerSupply.primitive_double_prime_power (q:=q) (by omega)
      (Nat.odd_iff.mpr (by omega)) hp hpO i
  let r (i:ℕ):ℕ:=Classical.choose (ex i)
  have hR (i:ℕ):(r i).Prime∧r i≠2∧r i≠q∧orderOf (q:ZMod (r i))=2*p^(i+1):=
    Classical.choose_spec (ex i)
  have hInj:Set.InjOn r ↑(range E):=by
    intro i hi j hj he
    have h1:=(hR i).2.2.2
    have h2:=(hR j).2.2.2
    rw [he] at h1
    have hPow:p^(i+1)=p^(j+1):=by omega
    have hh:=Nat.pow_right_injective hp.one_lt hPow
    omega
  let S:=(range E).image r
  have hCard:S.card=E:=by unfold S;rw [card_image_of_injOn hInj,card_range]
  let R:=∏s∈S,s
  obtain ⟨hR0,hRC,hR2,hPay,hP,hQ,hRes⟩:=ArbitraryCreditReserve.bank (p:=p) (q:=q) (F:=G q B) (c:=0)
    hp hq (Gpos _ _ hB) S (by
      intro s hs
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hs
      obtain ⟨hr,hr2,hrq,hOrd⟩:=hR i
      have hiE:i<E:=mem_range.mp hi
      let _ : Fact (r i).Prime:=⟨hr⟩
      have hNZ:(q:ZMod (r i))≠0:=by
        intro hz
        rw [hz,orderOf_zero] at hOrd
        have hPos:0<2*p^(i+1):=Nat.mul_pos (by decide) (pow_pos hp.pos _)
        omega
      have hOD:=ZMod.orderOf_dvd_card_sub_one hNZ
      rw [hOrd] at hOD
      have hpD:p∣r i-1:=((dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 2)).trans hOD
      have hLt:p<r i:=by have hh:=Nat.le_of_dvd (show 0<r i-1 by have:=hr.two_le;omega) hpD;omega
      have hPquiet:¬p∣r i+1:=by
        intro hPlus
        have hTwo:=Nat.dvd_sub hPlus hpD
        rw [show r i+1-(r i-1)=2 by have:=hr.two_le;omega] at hTwo
        exact Nat.not_dvd_of_pos_of_lt (by decide:0<2) (by omega) hTwo
      have hQquiet:=TernaryNeutralSupply.neutral_of_order_twice_odd hq hr hq4 hr2 hrq.symm hpO.pow hOrd
      have hLayer':2*p^(i+1)∣B:=(Nat.mul_dvd_mul_left 2 (pow_dvd_pow _ (by omega))).trans hLayer
      have hFund:=TernaryReserve.order_funds hq.one_lt hr (by have:=pow_pos hp.pos (i+1);omega) hOrd hLayer'
      exact ⟨hr,hr2,hLt.ne',hrq,hFund,Nat.factorization_eq_zero_of_not_dvd hPquiet,hQquiet⟩)
  refine ⟨R,hR0,hRC,hR2,hPay,?_,hQ,?_⟩
  · simpa using hP
  · rwa [hCard] at hRes

theorem neutral_p_layers_general {p q B E:ℕ} (hp:p.Prime) (hq:q.Prime) (hp3:3≤p) (hCase:q%4=3∨(q%4=1∧p%4=3∧p∣q+1))
    (hB:0<B) (hLayer:2*p^E∣B):
    ∃R:ℕ,0<R∧R.Coprime (p*q)∧R.Coprime 2∧R∣G q B∧
      v p (sig R)=0∧v q (sig R)=0∧2^E∣sig R:=by
  classical
  have hpO:Odd p:=hp.odd_of_ne_two (by omega)
  have ex (i:ℕ):∃r:ℕ,r.Prime∧r≠2∧r≠q∧orderOf (q:ZMod r)=2*p^(i+1)∧¬q∣r+1:=by
    rcases hCase with hq4|⟨hq4,hp4,hDiv⟩
    · obtain ⟨r,hr,hr2,hrq,hOrd⟩:=PrimitiveLayerSupply.primitive_double_prime_power
        (q:=q) (by omega) (Nat.odd_iff.mpr (by omega)) hp hpO i
      exact ⟨r,hr,hr2,hrq,hOrd,TernaryNeutralSupply.neutral_of_order_twice_odd hq hr hq4 hr2 hrq.symm hpO.pow hOrd⟩
    · have hq3:3≤q:=by have:=hq.two_le;omega
      have hqO:Odd q:=hq.odd_of_ne_two (by omega)
      obtain ⟨r,hr,hr2,hrq,hr4,hOrd⟩:=RevisitParityDonor.primitive_three_mod_four hq3 hqO hq4 hp hpO hp4 hDiv i
      exact ⟨r,hr,hr2,hrq,hOrd,RevisitParityDonor.quiet_prime_three_mod_four hq hr hq4 hr4 hOrd⟩
  let r (i:ℕ):ℕ:=Classical.choose (ex i)
  have hR (i:ℕ):(r i).Prime∧r i≠2∧r i≠q∧orderOf (q:ZMod (r i))=2*p^(i+1)∧¬q∣r i+1:=
    Classical.choose_spec (ex i)
  have hInj:Set.InjOn r ↑(range E):=by
    intro i hi j hj he
    have h1:=(hR i).2.2.2.1
    have h2:=(hR j).2.2.2.1
    rw [he] at h1
    have hPow:p^(i+1)=p^(j+1):=by omega
    have hh:=Nat.pow_right_injective hp.one_lt hPow
    omega
  let S:=(range E).image r
  have hCard:S.card=E:=by unfold S;rw [card_image_of_injOn hInj,card_range]
  let R:=∏s∈S,s
  obtain ⟨hR0,hRC,hR2,hPay,hP,hQ,hRes⟩:=ArbitraryCreditReserve.bank (p:=p) (q:=q) (F:=G q B) (c:=0)
    hp hq (Gpos _ _ hB) S (by
      intro s hs
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hs
      obtain ⟨hr,hr2,hrq,hOrd,hQquiet⟩:=hR i
      have hiE:i<E:=mem_range.mp hi
      let _ : Fact (r i).Prime:=⟨hr⟩
      have hNZ:(q:ZMod (r i))≠0:=by
        intro hz
        rw [hz,orderOf_zero] at hOrd
        have hPos:0<2*p^(i+1):=Nat.mul_pos (by decide) (pow_pos hp.pos _)
        omega
      have hOD:=ZMod.orderOf_dvd_card_sub_one hNZ
      rw [hOrd] at hOD
      have hpD:p∣r i-1:=((dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 2)).trans hOD
      have hLt:p<r i:=by have hh:=Nat.le_of_dvd (show 0<r i-1 by have:=hr.two_le;omega) hpD;omega
      have hPquiet:¬p∣r i+1:=by
        intro hPlus
        have hTwo:=Nat.dvd_sub hPlus hpD
        rw [show r i+1-(r i-1)=2 by have:=hr.two_le;omega] at hTwo
        exact Nat.not_dvd_of_pos_of_lt (by decide:0<2) (by omega) hTwo
      have hLayer':2*p^(i+1)∣B:=(Nat.mul_dvd_mul_left 2 (pow_dvd_pow _ (by omega))).trans hLayer
      have hFund:=TernaryReserve.order_funds hq.one_lt hr (by have:=pow_pos hp.pos (i+1);omega) hOrd hLayer'
      exact ⟨hr,hr2,hLt.ne',hrq,hFund,Nat.factorization_eq_zero_of_not_dvd hPquiet,hQquiet⟩)
  refine ⟨R,hR0,hRC,hR2,hPay,?_,hQ,?_⟩
  · simpa using hP
  · rwa [hCard] at hRes

theorem neutral_p_order_layers {p q B:ℕ} (hp:p.Prime) (hq:q.Prime) (hp3:3≤p) (hq4:q%4=3)
    (hB:0<B) (I:Finset ℕ) (hLayer:∀i∈I,Odd i∧p∣i∧2*i∣B):
    ∃R:ℕ,0<R∧R.Coprime (p*q)∧R.Coprime 2∧R∣G q B∧
      v p (sig R)=0∧v q (sig R)=0∧2^I.card∣sig R:=by
  classical
  have ex (i:ℕ) (hi:i∈I):∃r:ℕ,r.Prime∧r≠2∧r≠q∧orderOf (q:ZMod r)=2*i:=by
    have hi1:1 < i := by
      have hi0:0 < i :=(hLayer i hi).1.pos
      have hh:=Nat.le_of_dvd hi0 (hLayer i hi).2.1
      omega
    exact CompositeNeutralReserve.negative_order (q:=q) (by omega) hi1 (hLayer i hi).1
  let r (i:ℕ):ℕ:=if hi:i∈I then Classical.choose (ex i hi) else 0
  have hR (i:ℕ) (hi:i∈I):(r i).Prime∧r i≠2∧r i≠q∧orderOf (q:ZMod (r i))=2*i:=by
    unfold r
    rw [dif_pos hi]
    exact Classical.choose_spec (ex i hi)
  have hInj:Set.InjOn r ↑I:=by
    intro i hi j hj h
    have h1:=(hR i hi).2.2.2
    have h2:=(hR j hj).2.2.2
    rw [h] at h1
    omega
  let S:=I.image r
  have hCard:S.card=I.card:=by unfold S;rw [card_image_of_injOn hInj]
  let R:=∏s∈S,s
  obtain ⟨hR0,hRC,hR2,hPay,hP,hQ,hRes⟩:=ArbitraryCreditReserve.bank (p:=p) (q:=q) (F:=G q B) (c:=0)
    hp hq (Gpos _ _ hB) S (by
      intro s hs
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hs
      obtain ⟨hr,hr2,hrq,hOrd⟩:=hR i hi
      let _ : Fact (r i).Prime:=⟨hr⟩
      have hNZ:(q:ZMod (r i))≠0:=by
        intro hz
        rw [hz,orderOf_zero] at hOrd
        have hPos:0<2*i:=Nat.mul_pos (by decide) ((hLayer i hi).1.pos)
        omega
      have hOD:=ZMod.orderOf_dvd_card_sub_one hNZ
      rw [hOrd] at hOD
      have hpD:p∣r i-1:=(dvd_mul_of_dvd_right (hLayer i hi).2.1 2).trans hOD
      have hLt:p<r i:=by have hh:=Nat.le_of_dvd (show 0<r i-1 by have:=hr.two_le;omega) hpD;omega
      have hPquiet:¬p∣r i+1:=by
        intro hPlus
        have hTwo:=Nat.dvd_sub hPlus hpD
        rw [show r i+1-(r i-1)=2 by have:=hr.two_le;omega] at hTwo
        exact Nat.not_dvd_of_pos_of_lt (by decide:0<2) (by omega) hTwo
      have hQquiet:=TernaryNeutralSupply.neutral_of_order_twice_odd hq hr hq4 hr2 hrq.symm (hLayer i hi).1 hOrd
      have hLayer':2*i∣B:=(hLayer i hi).2.2
      have hFund:=TernaryReserve.order_funds hq.one_lt hr (by have :=(hLayer i hi).1.pos;omega) hOrd hLayer'
      exact ⟨hr,hr2,hLt.ne',hrq,hFund,Nat.factorization_eq_zero_of_not_dvd hPquiet,hQquiet⟩)
  refine ⟨R,hR0,hRC,hR2,hPay,?_,hQ,?_⟩
  · simpa using hP
  · rwa [hCard] at hRes

/-- A high-carry source with enough neutral layers needs only
ONE suitable binary return, not a reserve for both choices.
This repairs arbitrary old receiver exponents when its
compensated length avoids the other target's gate. -/
theorem high_source_repair {p q a b L:ℕ} (hp:p.Prime) (hq:q.Prime) (hne:p≠q) (hp3:3≤p) (hq4:q%4=3)
    (ha:0<a) (hb:0<b) (hL:0<L)
    (hLayer:2*p^(L-1)∣b+1)
    (hBinaryQuiet:¬q∣G 2 L)
    (hTargetQuiet:¬q∣G p (a+v p (G q (b+1))+v p (G 2 L)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨R,hR,hRC,hR2,hPay,hP,hQ,hRes⟩:=neutral_p_layers hp hq hp3 hq4 (by omega:0<b+1) hLayer
  let H:=2^(L-1)*R
  have hH:0<H:=Nat.mul_pos (pow_pos (by decide) _) hR
  have hSig:sig H=G 2 L*sig R:=by
    unfold H
    rw [sigmul (hR2.symm.pow_left _),gpow Nat.prime_two,show L-1+1=L by omega]
  have hHC:H.Coprime (p*q):=by
    have h2:(2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right
      ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
    exact (h2.pow_left _).mul_left hRC
  have hF:0<G q (b+1):=Gpos _ _ (by omega)
  have hPaid:H∣G q (b+1)*sig R:=by simpa [H,mul_comm] using Nat.mul_dvd_mul hRes hPay
  have hPaid':H∣G q (b+1)*sig H:=by
    rw [hSig,show G q (b+1)*(G 2 L*sig R)=G 2 L*(G q (b+1)*sig R) by ring]
    exact hPaid.trans (dvd_mul_left _ _)
  have hDebt:=UniformNeutralShift.debt_of_paid hH hF hPaid'
  have hVq:v q (sig H)=0:=by
    rw [hSig,v_mul (Gpos _ _ hL) (sig_pos hR),
      show v q (G 2 L)=0 from Nat.factorization_eq_zero_of_not_dvd hBinaryQuiet,hQ,add_zero]
  have hVp:v p (sig H)=v p (G 2 L):=by rw [hSig,v_mul (Gpos _ _ hL) (sig_pos hR),hP,add_zero]
  let x:=a+v p (G q (b+1))+v p (G 2 L)
  have hQzero:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd hTargetQuiet
  have hm:0<p^x*q^b*H:=Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH
  refine ⟨p^x*q^b*H,hm,?_⟩
  rcases lt_or_gt_of_ne hne with hpq|hqp
  · exact (PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr
      ⟨by rw [hVp],by rw [hVq,hQzero,add_zero,add_zero],hDebt.trans (dvd_mul_left _ _)⟩
  · have hHC':H.Coprime (q*p):=by rwa [mul_comm]
    have hD':Den (q^b*p^x*H)=q^b*p^a:=(PairFundedModes.funded_ledger hq hp hqp hb ha hH hHC').mpr
      ⟨by rw [hVq,hQzero,add_zero,add_zero],by rw [hVp],hDebt.trans (dvd_mul_right _ _)⟩
    rwa [mul_comm (q^b) (p^x),mul_comm (q^b) (p^a)] at hD'

theorem high_source_repair_general {p q a b L:ℕ} (hp:p.Prime) (hq:q.Prime) (hne:p≠q) (hp3:3≤p) (hCase:q%4=3∨(q%4=1∧p%4=3∧p∣q+1))
    (ha:0<a) (hb:0<b) (hL:0<L)
    (hLayer:2*p^(L-1)∣b+1)
    (hBinaryQuiet:¬q∣G 2 L)
    (hTargetQuiet:¬q∣G p (a+v p (G q (b+1))+v p (G 2 L)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨R,hR,hRC,hR2,hPay,hP,hQ,hRes⟩:=neutral_p_layers_general hp hq hp3 hCase (by omega:0<b+1) hLayer
  let H:=2^(L-1)*R
  have hH:0<H:=Nat.mul_pos (pow_pos (by decide) _) hR
  have hSig:sig H=G 2 L*sig R:=by
    unfold H
    rw [sigmul (hR2.symm.pow_left _),gpow Nat.prime_two,show L-1+1=L by omega]
  have hHC:H.Coprime (p*q):=by
    have h2:(2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right
      ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
    exact (h2.pow_left _).mul_left hRC
  have hF:0<G q (b+1):=Gpos _ _ (by omega)
  have hPaid:H∣G q (b+1)*sig R:=by simpa [H,mul_comm] using Nat.mul_dvd_mul hRes hPay
  have hPaid':H∣G q (b+1)*sig H:=by
    rw [hSig,show G q (b+1)*(G 2 L*sig R)=G 2 L*(G q (b+1)*sig R) by ring]
    exact hPaid.trans (dvd_mul_left _ _)
  have hDebt:=UniformNeutralShift.debt_of_paid hH hF hPaid'
  have hVq:v q (sig H)=0:=by
    rw [hSig,v_mul (Gpos _ _ hL) (sig_pos hR),
      show v q (G 2 L)=0 from Nat.factorization_eq_zero_of_not_dvd hBinaryQuiet,hQ,add_zero]
  have hVp:v p (sig H)=v p (G 2 L):=by rw [hSig,v_mul (Gpos _ _ hL) (sig_pos hR),hP,add_zero]
  let x:=a+v p (G q (b+1))+v p (G 2 L)
  have hQzero:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd hTargetQuiet
  have hm:0<p^x*q^b*H:=Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH
  refine ⟨p^x*q^b*H,hm,?_⟩
  rcases lt_or_gt_of_ne hne with hpq|hqp
  · exact (PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr
      ⟨by rw [hVp],by rw [hVq,hQzero,add_zero,add_zero],hDebt.trans (dvd_mul_left _ _)⟩
  · have hHC':H.Coprime (q*p):=by rwa [mul_comm]
    have hD':Den (q^b*p^x*H)=q^b*p^a:=(PairFundedModes.funded_ledger hq hp hqp hb ha hH hHC').mpr
      ⟨by rw [hVq,hQzero,add_zero,add_zero],by rw [hVp],hDebt.trans (dvd_mul_right _ _)⟩
    rwa [mul_comm (q^b) (p^x),mul_comm (q^b) (p^a)] at hD'

theorem high_source_repair_orders {p q a b L:ℕ} (hp:p.Prime) (hq:q.Prime) (hne:p≠q) (hp3:3≤p) (hq4:q%4=3)
    (ha:0<a) (hb:0<b) (hL:0<L)
    (I:Finset ℕ) (hCount:L-1≤I.card)
    (hLayer:∀i∈I,Odd i∧p∣i∧2*i∣b+1)
    (hBinaryQuiet:¬q∣G 2 L)
    (hTargetQuiet:¬q∣G p (a+v p (G q (b+1))+v p (G 2 L)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨R,hR,hRC,hR2,hPay,hP,hQ,hRes⟩:=neutral_p_order_layers hp hq hp3 hq4 (by omega:0<b+1) I hLayer
  have hRes':2^(L-1)∣sig R:=(pow_dvd_pow 2 hCount).trans hRes
  let H:=2^(L-1)*R
  have hH:0<H:=Nat.mul_pos (pow_pos (by decide) _) hR
  have hSig:sig H=G 2 L*sig R:=by
    unfold H
    rw [sigmul (hR2.symm.pow_left _),gpow Nat.prime_two,show L-1+1=L by omega]
  have hHC:H.Coprime (p*q):=by
    have h2:(2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right
      ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
    exact (h2.pow_left _).mul_left hRC
  have hF:0<G q (b+1):=Gpos _ _ (by omega)
  have hPaid:H∣G q (b+1)*sig R:=by simpa [H,mul_comm] using Nat.mul_dvd_mul hRes' hPay
  have hPaid':H∣G q (b+1)*sig H:=by
    rw [hSig,show G q (b+1)*(G 2 L*sig R)=G 2 L*(G q (b+1)*sig R) by ring]
    exact hPaid.trans (dvd_mul_left _ _)
  have hDebt:=UniformNeutralShift.debt_of_paid hH hF hPaid'
  have hVq:v q (sig H)=0:=by
    rw [hSig,v_mul (Gpos _ _ hL) (sig_pos hR),
      show v q (G 2 L)=0 from Nat.factorization_eq_zero_of_not_dvd hBinaryQuiet,hQ,add_zero]
  have hVp:v p (sig H)=v p (G 2 L):=by rw [hSig,v_mul (Gpos _ _ hL) (sig_pos hR),hP,add_zero]
  let x:=a+v p (G q (b+1))+v p (G 2 L)
  have hQzero:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd hTargetQuiet
  have hm:0<p^x*q^b*H:=Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH
  refine ⟨p^x*q^b*H,hm,?_⟩
  rcases lt_or_gt_of_ne hne with hpq|hqp
  · exact (PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr
      ⟨by rw [hVp],by rw [hVq,hQzero,add_zero,add_zero],hDebt.trans (dvd_mul_left _ _)⟩
  · have hHC':H.Coprime (q*p):=by rwa [mul_comm]
    have hD':Den (q^b*p^x*H)=q^b*p^a:=(PairFundedModes.funded_ledger hq hp hqp hb ha hH hHC').mpr
      ⟨by rw [hVq,hQzero,add_zero,add_zero],by rw [hVp],hDebt.trans (dvd_mul_right _ _)⟩
    rwa [mul_comm (q^b) (p^x),mul_comm (q^b) (p^a)] at hD'

#print axioms neutral_p_layers
#print axioms neutral_p_layers_general
#print axioms neutral_p_order_layers
#print axioms high_source_repair
#print axioms high_source_repair_general
#print axioms high_source_repair_orders
end RevisitHighCarryRepair
