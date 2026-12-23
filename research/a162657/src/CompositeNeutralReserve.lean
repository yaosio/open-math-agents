import StableCreditReserve
import CompositePrimitiveSupply
namespace CompositeNeutralReserve
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 10000000

/-- Primitive prime of order twice ANY odd integer >1. -/
theorem negative_order {q t:ℕ} (hq3:3≤q) (ht1:1<t) (htO:Odd t):
    ∃s:ℕ,s.Prime∧s≠2∧s≠q∧orderOf (q:ZMod s)=2*t:=by
  have hOddPrime:∃r:ℕ,r.Prime∧r≠2∧r∣2*t:=by
    let r:=t.minFac
    have hr:r.Prime:=Nat.minFac_prime (by omega)
    have hrD:r∣t:=Nat.minFac_dvd _
    exact ⟨r,hr,htO.ne_two_of_dvd_nat hrD,dvd_mul_of_dvd_right hrD 2⟩
  obtain ⟨s,hs,ho⟩:=CompositePrimitiveSupply.exists_prime_of_exact_order hq3 (by omega :1<2*t) hOddPrime
  let _ : Fact s.Prime:=⟨hs⟩
  have hNZ:(q:ZMod s)≠0:=by
    intro h
    rw [h,orderOf_zero] at ho
    omega
  have hs2:s≠2:=by
    have hd:=ZMod.orderOf_dvd_card_sub_one hNZ
    rw [ho] at hd
    intro h
    rw [h] at hd
    simp at hd
  have hsq:s≠q:=by
    intro h
    subst s
    exact hNZ (ZMod.natCast_self q)
  exact ⟨s,hs,hs2,hsq,ho⟩

/-- Collect all available odd-divisor negative layers at a source
3 mod 4, removing at most ONE layer for the other target p. This reuses
the historical primitive-layer and reciprocity results, and improves
the loss budget specialized to two target primes. -/
theorem reserve {p q B E:ℕ} (hp:p.Prime) (hq:q.Prime) (hq4:q%4=3)
    (hB:0<B) (I:Finset ℕ) (hCount:E+1≤I.card)
    (hI:∀t∈I,1<t∧Odd t∧2*t∣B):
    ∃R:ℕ,0<R∧R.Coprime (p*q)∧R.Coprime 2∧R∣G q B∧
      v q (sig R)=0∧2^E∣sig R:=by
  classical
  have hq3:3≤q:=by omega
  have hqo:Odd q:=Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hq4)
  have ex(t:ℕ)(ht:t∈I):∃s:ℕ,s.Prime∧s≠2∧s≠q∧orderOf (q:ZMod s)=2*t:=by
    obtain ⟨ht1,htO,_⟩:=hI t ht
    exact negative_order hq3 ht1 htO
  let r:=fun t:ℕ=>if ht:t∈I then Classical.choose (ex t ht) else 0
  have hR(t:ℕ)(ht:t∈I):(r t).Prime∧r t≠2∧r t≠q∧orderOf (q:ZMod (r t))=2*t:=by
    unfold r
    rw [dif_pos ht]
    exact Classical.choose_spec (ex t ht)
  have hInj:Set.InjOn r I:=by
    intro i hi j hj h
    have h1:=(hR i hi).2.2.2
    have h2:=(hR j hj).2.2.2
    rw [h] at h1
    omega
  let S:=I.image r
  let V:=S.erase p
  have hCard:S.card=I.card:=card_image_of_injOn hInj
  have hV:E≤V.card:=by
    unfold V
    by_cases h:p∈S
    · rw [card_erase_of_mem h,hCard];omega
    · rw [erase_eq_of_notMem h,hCard];omega
  obtain ⟨R,hR0,hRC,hR2,_,hPay,hQ,hP⟩:=TernaryReserve.collect (M:=1) hp hq (Gpos q B hB) V
    (by
      intro s hs
      have hsp:s≠p:=(mem_erase.mp hs).1
      have hsS:s∈S:=(mem_erase.mp hs).2
      obtain ⟨t,ht,rfl⟩:=mem_image.mp hsS
      obtain ⟨ht1,htO,hDiv⟩:=hI t ht
      have hr:=hR t ht
      have ht0:0<t:=by omega
      have hPay:=TernaryReserve.order_funds hq.one_lt hr.1 (by omega :1<2*t) hr.2.2.2 hDiv
      have hNeu:=TernaryNeutralSupply.neutral_of_order_twice_odd hq hr.1 hq4 hr.2.1 hr.2.2.1.symm htO hr.2.2.2
      exact ⟨hr.1,hr.2.1,hsp,hr.2.2.1,hr.1.not_dvd_one,hPay,hNeu⟩)
  exact ⟨R,hR0,hRC,hR2,hPay,hQ,(pow_dvd_pow 2 hV).trans hP⟩
theorem all_odd_divisor_layers_from_return {p q M:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p) (hq4:q%4=3) (hM:0<M) (hP:p∣G 2 M):
    ∃T:ℕ,(T=M∨T=M*p) ∧ ∀a b:ℕ,0<a→0<b→
    ∀I:Finset ℕ,T*p≤I.card→
      (∀t∈I,1<t∧Odd t∧2*t∣b+v q (G 2 T)+1)→
      ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨T,hT,hT0,hPstep,hQstep⟩:=UniversalBinaryShift.adjacent_choice hp hq hpq hp3 hM hP
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  refine ⟨T,hT,?_⟩
  intro a b ha hb I hCard hI
  have hCount:T*p-1+1≤I.card:=by have hh:=Nat.mul_pos hT0 hp.pos;omega
  obtain ⟨R,hR,hRC,hR2,hPay,hQuiet,hRes⟩:=reserve hp hq hq4
    (by omega :0<b+v q (G 2 T)+1) I hCount hI
  exact UniformNeutralShift.close hp hq hpq hp3 ha hb hg hGate hT0 hPstep hQstep hR hRC hR2 hPay hQuiet hRes


theorem all_odd_divisor_layers {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p) (hq4:q%4=3):
    ∃T:ℕ,(T=p-1∨T=(p-1)*p) ∧ ∀a b:ℕ,0<a→0<b→
    ∀I:Finset ℕ,T*p≤I.card→
      (∀t∈I,1<t∧Odd t∧2*t∣b+v q (G 2 T)+1)→
      ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hD:=natural_fermat hp (by decide :0<2)
    (fun h=>(not_le_of_gt (by omega :2<p)) (Nat.le_of_dvd (by decide :0<2) h))
  have hEq:=G_sub_one 2 (p-1) (by decide)
  simp only [Nat.reduceSubDiff,one_mul] at hEq
  have hP:p∣G 2 (p-1):=by simpa [hEq] using hD
  obtain ⟨T,hT,hT0,hPstep,hQstep⟩:=UniversalBinaryShift.adjacent_choice hp hq hpq hp3 (by omega :0<p-1) hP
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  refine ⟨T,hT,?_⟩
  intro a b ha hb I hCard hI
  have hCount:T*p-1+1≤I.card:=by have hh:=Nat.mul_pos hT0 hp.pos;omega
  obtain ⟨R,hR,hRC,hR2,hPay,hQuiet,hRes⟩:=reserve hp hq hq4
    (by omega :0<b+v q (G 2 T)+1) I hCount hI
  exact UniformNeutralShift.close hp hq hpq hp3 ha hb hg hGate hT0 hPstep hQstep hR hRC hR2 hPay hQuiet hRes

theorem smaller_composite_layers {p q a b E:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (hp4:p%4=3) (ha:0<a) (hb:0<b) (hQuietP:¬p∣G q (b+1))
    (hBP:v p (G 2 (E+1))=1) (hBQ:v q (G 2 (E+1))=0)
    (I:Finset ℕ) (hCount:2*E≤I.card)
    (hI:∀t∈I,1<t∧Odd t∧2*t∣a+2):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  by_contra hNo
  have hp3:3≤p:=by omega
  have hPz:v p (G q (b+1))=0:=Nat.factorization_eq_zero_of_not_dvd hQuietP
  have hQuietQ:=GeneralCouponRoughness.shifted_quiet hp hq hpq hNo
  rw [hPz,add_zero] at hQuietQ
  have hpo:Odd p:=hp.odd_of_ne_two (by omega)
  have ex(t:ℕ)(ht:t∈I):∃s:ℕ,s.Prime∧s≠2∧s≠p∧orderOf (p:ZMod s)=2*t:=by
    obtain ⟨ht1,htO,_⟩:=hI t ht
    exact negative_order hp3 ht1 htO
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
  have hSol:=BinarySelfReserve.neutral_card hp hq hpq hp3 ha hb hQuietP hQuietQ hBP hBQ V (by omega) (by
    intro s hs
    obtain ⟨t,ht,rfl⟩:=mem_image.mp hs
    obtain ⟨ht1,htO,hDiv⟩:=hI t ht
    have hr:=hR t ht
    have ht0:0<t:=by omega
    have hPay:=TernaryReserve.order_funds hp.one_lt hr.1 (by omega :1<2*t) hr.2.2.2 hDiv
    have hrq:r t≠q:=fun hh=>hQuietQ (hh ▸ hPay)
    have hNeu:=TernaryNeutralSupply.neutral_of_order_twice_odd hp hr.1 hp4 hr.2.1 hr.2.2.1.symm htO hr.2.2.2
    exact ⟨hr.1,hr.2.1,hr.2.2.1,hrq,hPay,hNeu⟩)
  exact hNo hSol
#print axioms smaller_composite_layers
#print axioms all_odd_divisor_layers_from_return
#print axioms all_odd_divisor_layers
#print axioms reserve
end CompositeNeutralReserve
