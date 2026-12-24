import RevisitMixedLayerReserve
namespace RevisitPricedCoupon
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 12000000

/-- A paid binary coupon block with arbitrary powered odd part can
have much lower actual binary debt than its row length. High
primitive layers fund only this debt. Empty bank or coupon steers
the receiver so long as the coupon charge misses the opposite gate. -/
theorem priced_coupon_source {p q L H I E:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hL:0<L) (hH:0<H) (hHC:H.Coprime (p*q)) (hH2:H.Coprime 2)
    (hBound:∀s:ℕ,s.Prime→s∣H→s≤p^(I+1))
    (hPaid:H∣G 2 L*sig H) (hQ:v q (sig H)=0) (hBinaryQuiet:¬q∣G 2 L)
    (hCost:L-1≤E+v 2 (sig H))
    (g:ℕ) (hg:2≤g) (hGate:∀l:ℕ,q∣G p l↔g∣l)
    (hCredit:¬g∣v p (sig H)+v p (G 2 L)):
    ∀a b D:ℕ,0<a→0<b→0<D→(q:ZMod p)^D=1→D*p^(I+E)∣b+1→
      ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  intro a b D ha hb hD hAct hSource
  let _ : Fact q.Prime := ⟨hq⟩
  have hSign:(p:ZMod q)≠1∧(p:ZMod q)≠ -1:=by
    constructor
    · intro h
      have hh:p%q=1%q:=(ZMod.natCast_eq_natCast_iff p 1 q).mp (by simpa using h)
      rw [Nat.mod_eq_of_lt hpq,Nat.mod_eq_of_lt hq.one_lt] at hh
      omega
    · intro h
      have hh:((p+1:ℕ):ZMod q)=0:=by push_cast;rw [h];norm_num
      have hDiv:q∣p+1:=(ZMod.natCast_eq_zero_iff _ _).mp hh
      have hLt:p+1<q:=by
        have hpO:=Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        have hqO:=Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
        omega
      exact Nat.not_dvd_of_pos_of_lt (by omega) hLt hDiv
  let M:=a+v p (G q (b+1))+1
  by_cases hBlock:q∣G p M
  · have hN:¬q∣G p (M+(v p (sig H)+v p (G 2 L))):=by
      intro h
      have h1:g∣M:=(hGate _).mp hBlock
      have h2:g∣M+(v p (sig H)+v p (G 2 L)):=(hGate _).mp h
      have hh:=Nat.dvd_sub h2 h1
      rw [show M+(v p (sig H)+v p (G 2 L))-M=v p (sig H)+v p (G 2 L) by omega] at hh
      exact hCredit hh
    have hPay':H∣G q (b+1)*sig H*G 2 L:=by
      rw [show G q (b+1)*sig H*G 2 L=G q (b+1)*(G 2 L*sig H) by ring]
      exact dvd_mul_of_dvd_right hPaid _
    exact RevisitLayerDescendants.universal_cyclic_bank hp hq hpq.ne hp3 (by omega) ha hb hD hL hAct hSign hSource
      hH hHC hH2 hBound hPay' hQ (by omega) hBinaryQuiet (by simpa [M,add_assoc,add_comm,add_left_comm] using hN)
  · exact RevisitLayerDescendants.final_source_bank hp hq hpq.ne ha hb (H:=1) (by decide) (by simp)
      (one_dvd _) (by simp [sig,v]) (by simpa [M,sig,v] using hBlock)

#print axioms priced_coupon_source
end RevisitPricedCoupon

namespace RevisitPricedCoupon
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid

/-- A coupon is independent of the eventual larger target prime.
Its exact binary deficit determines the price, and the small
helper primes determine the layer-disjointness offset. -/
def Coupon (p I E L H:ℕ):Prop:=
  0<L∧0<H∧H.Coprime p∧H.Coprime 2∧
  (∀s:ℕ,s.Prime→s∣H→s≤p^(I+1))∧
  H∣G 2 L*sig H∧L-1≤E+v 2 (sig H)∧
  v p (sig H)+v p (G 2 L)=1

theorem coupon_uniform_except {p q I E L H:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hCoupon:Coupon p I E L H) (hQuiet:¬q∣G 2 L*sig H):
    ∀a b:ℕ,0<a→0<b→p∣G q (b+1)→I+E≤v p (b+1)→
      ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨hL,hH,hHp,hH2,hBound,hPaid,hCost,hCharge⟩:=hCoupon
  have hQ:¬q∣sig H:=fun h=>hQuiet (dvd_mul_of_dvd_right h _)
  have hB:¬q∣G 2 L:=fun h=>hQuiet (dvd_mul_of_dvd_left h _)
  have hHq:H.Coprime q:=(hq.coprime_iff_not_dvd.mpr (fun h=>hQuiet (h.trans hPaid))).symm
  obtain ⟨g,hg,hGate,_⟩:=RevisitRankNeutral.exact_return hp hq hpq.ne
  have hCredit:¬g∣v p (sig H)+v p (G 2 L):=by
    rw [hCharge]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact RevisitUniformHighThreshold.valuation_from_source hp hq
    (priced_coupon_source hp hq hpq hp3 hL hH (hHp.mul_right hHq) hH2 hBound hPaid
      (Nat.factorization_eq_zero_of_not_dvd hQ) hB hCost g hg hGate hCredit)

theorem paired_coupon_uniform {p I₁ E₁ L₁ H₁ I₂ E₂ L₂ H₂:ℕ}
    (hp:p.Prime) (hp3:3≤p) (h1:Coupon p I₁ E₁ L₁ H₁) (h2:Coupon p I₂ E₂ L₂ H₂)
    (hCommon:∀q:ℕ,q.Prime→q∣(G 2 L₁*sig H₁).gcd (G 2 L₂*sig H₂)→q≤p):
    ∀q:ℕ,q.Prime→p<q→∀a b:ℕ,0<a→0<b→p∣G q (b+1)→max (I₁+E₁) (I₂+E₂)≤v p (b+1)→
      ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  intro q hq hpq a b ha hb hAct hVal
  by_cases hh:q∣G 2 L₁*sig H₁
  · have hQ:¬q∣G 2 L₂*sig H₂:=by
      intro h
      have hD:=Nat.dvd_gcd hh h
      exact (not_le_of_gt hpq) (hCommon q hq hD)
    exact coupon_uniform_except hp hq hpq hp3 h2 hQ a b ha hb hAct ((le_max_right _ _).trans hVal)
  · exact coupon_uniform_except hp hq hpq hp3 h1 hh a b ha hb hAct ((le_max_left _ _).trans hVal)

#print axioms coupon_uniform_except
#print axioms paired_coupon_uniform
end RevisitPricedCoupon
