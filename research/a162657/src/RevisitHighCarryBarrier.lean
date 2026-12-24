import RevisitFixedpointBound
import RevisitNeutralPeriod
namespace RevisitHighCarryBarrier
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 12000000

/-- A smaller positive integer has strictly smaller valuation
than a prime power that exceeds it. The larger p-adic part of
another summand is then invisible in the valuation of their sum. -/
theorem small_add_dominates {r A B:ℕ} (hr:r.Prime) (hA:0<A) (hB:0<B)
    (hSmall:B<r^(v r A)):v r (A+B)=v r B:=by
  have hLt:v r B<v r A:=by
    by_contra! hNo
    have hPow:r^(v r B)∣B:=(hr.pow_dvd_iff_le_factorization hB.ne').mpr le_rfl
    have hh:=Nat.le_of_dvd hB hPow
    have he:=Nat.pow_le_pow_right hr.pos hNo
    omega
  have hPay:r^(v r B+1)∣A:=(hr.pow_dvd_iff_le_factorization hA.ne').mpr (show v r B+1≤v r A by omega)
  rw [add_comm]
  exact RevisitNeutralPeriod.valuation_add_high hr hB hPay

/-- At an odd prime, either a dominant old p-adic part or a
unit old length gives the same useful upper bound on the
credit after a positive scaled correction. -/
theorem small_or_one_bound {r A B:ℕ} (hr:r.Prime) (hr3:3≤r) (hA:0<A) (hB:0<B)
    (h: B<r^(v r A)∨A=1):
    v r (A+B)≤B-1:=by
  rcases h with hSmall|rfl
  · rw [small_add_dominates hr hA hB hSmall]
    have hV:=RevisitFixedpointBound.twice_valuation_le hr hB
    omega
  · by_cases h1:B=1
    · subst B
      have hz:v r (1+1)=0:=Nat.factorization_eq_zero_of_not_dvd
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      rw [hz]
    · have hV:=RevisitFixedpointBound.twice_valuation_le hr (show 0<1+B by omega)
      omega

/-- The high-carry double-active phase can be certified
impossible for a target-only witness, without enumerating
huge geometric sums. Unlike the shallow two-phase obstruction,
this permits both initial credits to be nonzero and divisible
by the opposite gates. Large p/q-adic base lengths make any
possible correction dominate the old high-adic carry. The
resulting two scaled correction equations contradict small
base carries. -/
theorem double_active_impossible {p q a b d e K:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hp3:3≤p) (hq3:3≤q)
    (hd:2≤d) (he:2≤e)
    (hBack:∀l:ℕ,p∣G q l↔d∣l) (hFor:∀l:ℕ,q∣G p l↔e∣l)
    (hCarryP:∀l:ℕ,0<l→d∣l→v p (G q l)=v p (G q d)+v p (l/d))
    (hCarryQ:∀l:ℕ,0<l→e∣l→v q (G p l)=v q (G p e)+v q (l/e))
    (hA:e∣a+1) (hB:d∣b+1)
    (hC:v p (G q d)≤e) (hD:v q (G p e)≤d)
    (hStrict:v p (G q d)<e∨v q (G p e)<d)
    (hC0:0<v p (G q d)) (hD0:0<v q (G p e))
    (hInitialP:e∣v p (G q (b+1))) (hInitialQ:d∣v q (G p (a+1)))
    (hK:2*max (a+v p (G q d)) (b+v q (G p e))+2<2^(K+1))
    (hSmallP:v p (G q d)+K<e*q^(v q ((a+1)/e))∨(a+1)/e=1)
    (hSmallQ:v q (G p e)+K<d*p^(v p ((b+1)/d))∨(b+1)/d=1):
    ¬∃x y:ℕ,x=a+v p (G q (y+1))∧y=b+v q (G p (x+1)):=by
  rintro ⟨x,y,hx,hy⟩
  have hxPos:a<x:=by
    by_contra! hh
    have hxa:x=a:=by omega
    have hY:d∣y+1:=by
      rw [hy,hxa,show b+v q (G p (a+1))+1=(b+1)+v q (G p (a+1)) by ring]
      exact Nat.dvd_add hB hInitialQ
    have hAct:=hCarryP (y+1) (by omega) hY
    omega
  have hyPos:b<y:=by
    by_contra! hh
    have hyb:y=b:=by omega
    have hX:e∣x+1:=by
      rw [hx,hyb,show a+v p (G q (b+1))+1=(a+1)+v p (G q (b+1)) by ring]
      exact Nat.dvd_add hA hInitialP
    have hAct:=hCarryQ (x+1) (by omega) hX
    omega
  have hGateMult:=RevisitFixedpointBound.mutual_gate_multiple hp hq hBack hFor hx hy hxPos hyPos
  obtain ⟨U,hU⟩:=hGateMult.2 hA
  obtain ⟨V,hV⟩:=hGateMult.1 hB
  have hU0:0<U:=by
    by_contra! hh
    have hz:U=0:=by omega
    rw [hz,mul_zero] at hU
    omega
  have hV0:0<V:=by
    by_contra! hh
    have hz:V=0:=by omega
    rw [hz,mul_zero] at hV
    omega
  have hBounds:=RevisitFixedpointBound.fixedpoint_correction_bound hp hq hd he hBack hFor hCarryP hCarryQ hx hy hK
  have hUbound:U<q^(v q ((a+1)/e))∨(a+1)/e=1:=by
    rcases hSmallP with hSmall|hOne
    · left
      by_contra! hh
      have hLe:=Nat.mul_le_mul_left e hh
      rw [←hU] at hLe
      omega
    · exact Or.inr hOne
  have hVbound:V<p^(v p ((b+1)/d))∨(b+1)/d=1:=by
    rcases hSmallQ with hSmall|hOne
    · left
      by_contra! hh
      have hLe:=Nat.mul_le_mul_left d hh
      rw [←hV] at hLe
      omega
    · exact Or.inr hOne
  have hA0:0<(a+1)/e:=Nat.div_pos (Nat.le_of_dvd (by omega) hA) (by omega)
  have hB0:0<(b+1)/d:=Nat.div_pos (Nat.le_of_dvd (by omega) hB) (by omega)
  have hAX:x+1=e*((a+1)/e+U):=by rw [mul_add,Nat.mul_div_cancel' hA,←hU];omega
  have hBY:y+1=d*((b+1)/d+V):=by rw [mul_add,Nat.mul_div_cancel' hB,←hV];omega
  have hX:e∣x+1:=⟨_,hAX⟩
  have hY:d∣y+1:=⟨_,hBY⟩
  have hVC:=hCarryP (y+1) (by omega) hY
  have hUC:=hCarryQ (x+1) (by omega) hX
  rw [hU,hBY,Nat.mul_div_cancel_left _ (by omega:0<d)] at hVC
  rw [hV,hAX,Nat.mul_div_cancel_left _ (by omega:0<e)] at hUC
  have hVle:=small_or_one_bound hp hp3 hB0 hV0 hVbound
  have hUle:=small_or_one_bound hq hq3 hA0 hU0 hUbound
  have hEU:e*(U-1)+e=e*U:=by
    calc
      _=e*((U-1)+1):=by ring
      _=_:=by rw [show U-1+1=U by omega]
  have hDV:d*(V-1)+d=d*V:=by
    calc
      _=d*((V-1)+1):=by ring
      _=_:=by rw [show V-1+1=V by omega]
  have hE2:2*(U-1)≤e*(U-1):=Nat.mul_le_mul_right _ he
  have hD2:2*(V-1)≤d*(V-1):=Nat.mul_le_mul_right _ hd
  have hUV:U≤V:=by omega
  have hVU:V≤U:=by omega
  rcases hStrict with hC'|hD' <;> omega

#print axioms small_add_dominates
#print axioms small_or_one_bound
#print axioms double_active_impossible
end RevisitHighCarryBarrier
