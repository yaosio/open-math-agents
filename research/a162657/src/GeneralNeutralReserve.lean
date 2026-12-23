import TernaryReserve
namespace GeneralNeutralReserve
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 10000000

/-- Collect all available odd prime-power negative layers at a source
3 mod 4, removing at most ONE layer for the other target p. This reuses
the historical primitive-layer and reciprocity results, and improves
the loss budget specialized to two target primes. -/
theorem reserve {p q B E:ℕ} (hp:p.Prime) (hq:q.Prime) (hq4:q%4=3)
    (hB:0<B) (I:Finset ℕ) (hCount:E+1≤I.card)
    (hI:∀t∈I,∃ r i:ℕ,r.Prime∧Odd r∧t=r^(i+1)∧2*t∣B):
    ∃R:ℕ,0<R∧R.Coprime (p*q)∧R.Coprime 2∧R∣G q B∧
      v q (sig R)=0∧2^E∣sig R:=by
  classical
  have hq3:3≤q:=by omega
  have hqo:Odd q:=Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hq4)
  have ex(t:ℕ)(ht:t∈I):∃s:ℕ,s.Prime∧s≠2∧s≠q∧orderOf (q:ZMod s)=2*t:=by
    obtain ⟨r,i,hr,hrO,heq,_⟩:=hI t ht
    obtain ⟨s,hs,hs2,hsq,ho⟩:=PrimitiveLayerSupply.primitive_double_prime_power hq3 hqo hr hrO i
    exact ⟨s,hs,hs2,hsq,by rw [heq];exact ho⟩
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
      obtain ⟨l,i,hl,hlO,heq,hDiv⟩:=hI t ht
      have hr:=hR t ht
      have ht0:0<t:=by rw [heq];exact pow_pos hl.pos _
      have htO:Odd t:=heq.symm ▸ hlO.pow
      have hPay:=TernaryReserve.order_funds hq.one_lt hr.1 (by omega :1<2*t) hr.2.2.2 hDiv
      have hNeu:=TernaryNeutralSupply.neutral_of_order_twice_odd hq hr.1 hq4 hr.2.1 hr.2.2.1.symm htO hr.2.2.2
      exact ⟨hr.1,hr.2.1,hsp,hr.2.2.1,hr.1.not_dvd_one,hPay,hNeu⟩)
  exact ⟨R,hR0,hRC,hR2,hPay,hQ,(pow_dvd_pow 2 hV).trans hP⟩
#print axioms reserve
end GeneralNeutralReserve
