import RevisitUniformHighThreshold
namespace RevisitMixedLayerReserve
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 16000000

/-- Mixed source-layer reserve: use any finite set of distinct
activated prime-power orders relative to ONE common base q^D.
Layer prime need not be a target prime. Large orders avoid all
bounded protected primes, and the receiver credit may be arbitrary. -/
theorem mixed_reserve {p q B D M:ℕ} (hp:p.Prime) (hq:q.Prime) (hB:0<B) (hD:0<D)
    (S:Finset ℕ) (hS:∀n∈S, D*n∣B∧p≤n∧M≤n∧
      ∃ell i:ℕ,ell.Prime∧3≤ell∧n=ell^(i+1)∧(q:ZMod ell)^D=1∧
        (ell:ZMod q)≠1∧(ell:ZMod q)≠ -1)
    (hM:0<M):
    ∃R:ℕ,0<R∧R.Coprime (p*q)∧R.Coprime 2∧R.Coprime M∧
      R∣G q B∧v q (sig R)=0∧2^S.card∣sig R:=by
  classical
  have ex (n:ℕ) (hn:n∈S):∃r:ℕ,r.Prime∧r≠2∧r≠q∧r∣G q B∧orderOf ((q:ZMod r)^D)=n∧¬q∣r+1:=by
    obtain ⟨hDiv,hpN,hMN,ell,i,hEll,hEll3,hN,hAct,hSign⟩:=hS n hn
    obtain ⟨r,hr,hr2,hrq,hrEll,hrFund,hOrd,hQuiet⟩:=RevisitUniversalLayer.one_layer hEll hq hEll3 hD hAct hSign
    have hFund':r∣G q (D*n):=by
      rw [hN,pow_succ,←mul_assoc,G_times]
      exact dvd_mul_of_dvd_right hrFund _
    obtain ⟨k,hk⟩:=hDiv
    have hPay:r∣G q B:=by rw [hk,G_times];exact hFund'.trans (dvd_mul_right _ _)
    exact ⟨r,hr,hr2,hrq,hPay,hOrd.trans hN.symm,hQuiet⟩
  let r (n:ℕ):ℕ:=if hn:n∈S then Classical.choose (ex n hn) else 0
  have hr (n:ℕ) (hn:n∈S):(r n).Prime∧r n≠2∧r n≠q∧r n∣G q B∧orderOf ((q:ZMod (r n))^D)=n∧¬q∣r n+1:=by
    unfold r;rw [dif_pos hn];exact Classical.choose_spec (ex n hn)
  have hInj:Set.InjOn r ↑S:=by
    intro n hn k hk he
    have h1:=(hr n hn).2.2.2.2.1
    have h2:=(hr k hk).2.2.2.2.1
    rw [he] at h1
    omega
  let T:=S.image r
  have hCard:T.card=S.card:=by unfold T;rw [card_image_of_injOn hInj]
  obtain ⟨R,hR,hRC,hR2,hRM,hPay,hQuiet,hRes⟩:=TernaryReserve.collect (M:=M) hp hq (Gpos _ _ hB) T (by
    intro s hs
    obtain ⟨n,hn,rfl⟩:=mem_image.mp hs
    obtain ⟨hR,hR2,hRq,hFund,hOrd,hQuiet⟩:=hr n hn
    let _ : Fact (r n).Prime:=⟨hR⟩
    have hNZ:((q:ZMod (r n))^D)≠0:=by
      intro h
      rw [h,orderOf_zero] at hOrd
      have :=(hS n hn).2.1
      have :=hp.two_le
      omega
    have hOrder:=ZMod.orderOf_dvd_card_sub_one hNZ
    rw [hOrd] at hOrder
    have hSmall:n≤r n-1:=Nat.le_of_dvd (by have:=hR.two_le;omega) hOrder
    have hpN: p≤n:=(hS n hn).2.1
    have hMN:M≤n:=(hS n hn).2.2.1
    have hLt:p<r n:=by have:=hR.two_le;omega
    have hMLt:M<r n:=by have:=hR.two_le;omega
    exact ⟨hR,hR2,hLt.ne',hRq,Nat.not_dvd_of_pos_of_lt hM hMLt,hFund,hQuiet⟩)
  exact ⟨R,hR,hRC,hR2,hRM,hPay,hQuiet,by rwa [hCard] at hRes⟩

#print axioms mixed_reserve
end RevisitMixedLayerReserve

namespace RevisitMixedLayerReserve
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid

/-- All receiver exponents are soluble when the source row
has a large enough collection of distinct activated prime-power
orders, not necessarily powers of the receiver prime. -/
theorem mixed_orders_all_receiver {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p):
    ∃L r:ℕ,0<L∧r.Prime∧∀a b D:ℕ,0<a→0<b→0<D→
      ∀S:Finset ℕ,L-1≤S.card→
        (∀n∈S,D*n∣b+1∧p≤n∧r≤n∧
          ∃ell i:ℕ,ell.Prime∧3≤ell∧n=ell^(i+1)∧(q:ZMod ell)^D=1∧
            (ell:ZMod q)≠1∧(ell:ZMod q)≠ -1)→
        ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨g,hg,hGate,_⟩:=RevisitRankNeutral.exact_return Nat.prime_two hq (by omega)
  obtain ⟨e,he,hEGate,_⟩:=RevisitRankNeutral.exact_return hp hq hpq.ne
  obtain ⟨L,r,hL,hLC,hr,hrq,hrC,hRp,hRq,hRF⟩:=RevisitBinaryCoupon.exists_coupon hp hq hpq (by omega) (by omega:0<g)
  have hQuiet:¬q∣G 2 L:=by
    intro h
    have hD:g∣L:=(hGate _).mp h
    have hOne:g=1:=Nat.eq_one_of_dvd_coprimes hLC hD (dvd_refl _)
    omega
  have hR2:r.Coprime 2:=(Nat.coprime_primes hr Nat.prime_two).mpr (by omega)
  refine ⟨L,r,hL,hr,?_⟩
  intro a b D ha hb hD S hCard hS
  obtain ⟨R,hR,hRC,hR2',hRr,hPaid,hRQ,hRes⟩:=mixed_reserve hp hq (by omega:0<b+1) hD S hS hr.pos
  have hB:2^(L-1)∣sig R:=(pow_dvd_pow 2 hCard).trans hRes
  let M:=a+v p (G q (b+1))+v p (sig R)+v p (G 2 L)+1
  by_cases hBlock:q∣G p M
  · have hNot:¬q∣G p (M+1):=by
      intro h
      have h1:e∣M:=(hEGate _).mp hBlock
      have h2:e∣M+1:=(hEGate _).mp h
      have hh:=Nat.dvd_sub h2 h1
      rw [show M+1-M=1 by omega] at hh
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hh
    exact RevisitLayerDescendants.binary_descendants hp hq hpq.ne hp3 (by omega) ha hb hL hR hr.pos hRC hrC hR2' hR2 hRr
      (dvd_mul_of_dvd_left hPaid _) (hB.trans (dvd_mul_left _ _) |>.trans (dvd_mul_right _ _))
      (hRF.trans (dvd_mul_right _ _) |>.trans (dvd_mul_right _ _)) hRQ hRq hQuiet (by
        rw [hRp]
        simpa [M,add_assoc,add_comm,add_left_comm] using hNot)
  · exact RevisitForestRepair.source_bank_repair hp hq hpq.ne hp3 (by omega) ha hb hL hR hRC hR2'
      (dvd_mul_of_dvd_left hPaid _) (hB.trans (dvd_mul_left _ _)) hRQ hQuiet (by simpa [M] using hBlock)

#print axioms mixed_orders_all_receiver
end RevisitMixedLayerReserve
