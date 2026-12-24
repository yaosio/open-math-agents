import RevisitBankTransplant
import RevisitRowReplacement
namespace RevisitFractionalCatalyst
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 12000000

theorem link_scale_fraction {p L K W V A B:ℕ} (hB:0<B)
    (hBW:B∣W) (hBV:B∣V)
    (hEq:W*p^L*G p K=V*p^K*G p L):
    (W/B*A)*p^L*G p K=(V/B*A)*p^K*G p L:=by
  apply Nat.eq_of_mul_eq_mul_right hB
  calc
    _=A*((W/B*B)*p^L*G p K):=by ring
    _=A*(W*p^L*G p K):=by rw [Nat.div_mul_cancel hBW]
    _=A*(V*p^K*G p L):=by rw [hEq]
    _=A*((V/B*B)*p^K*G p L):=by rw [Nat.div_mul_cancel hBV]
    _=_:=by ring

/-- A rational abundancy multiplier can act as a reversible
catalyst just like an integer multiperfect block. Its reduced
denominator must divide the two row-state residuals; the
bank must be disjoint from the changed row. Then undo the
row adjustment after multiplying its neighbor by the bank. -/
theorem fractional_return {n p L K W V R H A B:ℕ} (hp:p.Prime)
    (hL:0<L) (hK:0<K) (hW:0<W) (hV:0<V) (hR:0<R)
    (hH:0<H) (hA:0<A) (hB:0<B) (hC:p.Coprime R) (hCH:p.Coprime H)
    (hBW:B∣W) (hBV:B∣V)
    (hEq:W*p^L*G p K=V*p^K*G p L)
    (hNeighbor:Reach n (p^(K-1)*R*H) (V/B*A)):
    Reach n (p^(L-1)*R*H) (W/B*A):=by
  have hW':0<W/B*A:=Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hW hBW) hB) hA
  have hV':0<V/B*A:=Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hV hBV) hB) hA
  have hR':0<R*H:=Nat.mul_pos hR hH
  have hC':p.Coprime (R*H):=hC.mul_right hCH
  have hEq':(V/B*A)*p^K*G p L=(W/B*A)*p^L*G p K:=
    (link_scale_fraction hB hBW hBV hEq).symm
  have hNeighbor':Reach n (p^(K-1)*(R*H)) (V/B*A):=by simpa [mul_assoc] using hNeighbor
  have hNew:=RevisitRowReplacement.replace_length hp hK hL hV' hW' hR' hC' hNeighbor' hEq'
  simpa [mul_assoc] using hNew

/-- Exact funded bank multiplier, not assumed integral. The
ratio of the two bank residuals determines the stock after
transplant; if A/B is reduced the divisibility follows from
the bank ledger. -/
theorem fractional_transplant {n M Z F H U A B k:ℕ} (hn:0<n) (h:Reach n M Z)
    (hBank:RevisitCanonicalWalk.Walk true F H U k)
    (hC:M.Coprime H) (hF:F∣Z) (hB:0<B) (hRatio:U*B=F*A)
    (hBZ:B∣Z):
    Reach n (M*H) (Z/B*A):=by
  obtain ⟨c,hc⟩:=hF
  have hOld:Reach n M (c*F):=by rw [mul_comm,←hc];exact h
  have hNew:=RevisitBankTransplant.transplant hn hBank hOld hC
  have he:c*U=Z/B*A:=by
    apply Nat.eq_of_mul_eq_mul_right hB
    calc
      _=c*(U*B):=by ring
      _=c*(F*A):=by rw [hRatio]
      _=Z*A:=by rw [hc];ring
      _=_:=by rw [mul_assoc,mul_comm A B,←mul_assoc,Nat.div_mul_cancel hBZ]
  rwa [he] at hNew

/-- A genuine "multiperfect imposter" at a row neighbor also
contradicts maximality: ratio A/B>1, denominator funded at
both endpoints, numerator avoids the cleared target.
No hypothesis that an integer-index block exists. -/
theorem fractional_barrier {n p t u M W L K R V H A B:ℕ}
    (hn:0<n) (h:Reach n M W) (ht:t.Prime) (hT:v t W=0)
    (hu:u.Prime) (hL:0<L) (hK:0<K) (hV:0<V) (hR:0<R) (hH:0<H)
    (hA:0<A) (hB:0<B) (hBig:B<A) (hC:u.Coprime R) (hCH:u.Coprime H)
    (hm:M=u^(L-1)*R) (hBW:B∣W) (hBV:B∣V)
    (hEq:W*u^L*G u K=V*u^K*G u L)
    (hNeighbor:Reach n (u^(K-1)*R*H) (V/B*A))
    (hNo:¬t∣A) (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):False:=by
  have hW:0<W:=(invariant hn h).2.1
  have hh:=fractional_return hu hL hK hW hV hR hH hA hB hC hCH hBW hBV hEq hNeighbor
  have hNew:Reach n (M*H) (W/B*A):=by rw [hm];exact hh
  have hQ:0<W/B:=Nat.div_pos (Nat.le_of_dvd hW hBW) hB
  have hGrow:W<W/B*A:=by
    calc
      _=W/B*B:=(Nat.div_mul_cancel hBW).symm
      _<W/B*A:=Nat.mul_lt_mul_of_pos_left hBig hQ
  have hTQ:v t (W/B)=0:=by
    have hDiv:W/B∣W:=Nat.div_dvd_of_dvd hBW
    have hLe:v t (W/B)≤v t W:=(Nat.factorization_le_iff_dvd hQ.ne' hW.ne').mpr hDiv t
    omega
  have hTA:v t A=0:=Nat.factorization_eq_zero_of_not_dvd hNo
  have hZero:v t (W/B*A)=0:=by rw [v_mul hQ hA,hTQ,hTA,zero_add]
  have hBound:=hMax _ _ hNew (Or.inr hZero)
  omega

#print axioms fractional_return
#print axioms fractional_transplant
#print axioms fractional_barrier
end RevisitFractionalCatalyst
