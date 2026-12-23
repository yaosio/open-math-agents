import RevisitPaidWalk
import SeventeenSixRankThree
namespace RevisitPaidTransition
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicBlockWalk RankTwoSaturation
set_option maxHeartbeats 9000000

/-- Geometric sums strictly outgrow the old sum after increasing a
prime exponent, relative to the new denominator factor. -/
theorem growth {p e d:ℕ} (hp:2≤p) (hd:0<d):
    p^d*G p (e+1)<G p (e+d+1):=by
  have hGeom (L:ℕ):G p (d+L)=G p d+p^d*G p L:=by
    induction L with
    | zero=>simp [G]
    | succ L ih=>
      rw [show d+(L+1)=d+L+1 by omega,Gsucc,Gsucc,ih,pow_add]
      ring
  have hg:G p (e+d+1)=G p d+p^d*G p (e+1):=by
    rw [show e+d+1=d+(e+1) by omega];exact hGeom _
  rw [hg]
  have hPos:=Gpos p d hd
  omega

theorem stock_increase {p e d Z W:ℕ} (hp:2≤p) (hd:0<d) (hZ:0<Z)
    (hEq:Z*G p (e+d+1)=W*p^d*G p (e+1)):Z<W:=by
  have hG:=growth (e:=e) hp hd
  have hlt:=Nat.mul_lt_mul_of_pos_left hG hZ
  rw [hEq] at hlt
  by_contra! h
  have hh:W*(p^d*G p (e+1))≤Z*(p^d*G p (e+1)):=Nat.mul_le_mul_right _ h
  rw [←mul_assoc] at hh
  omega

/-- Exact update using only the changed row, not refactoring the
whole previously constructed witness. -/
theorem ledger_step {n m Z p e d W R:ℕ} (hp:p.Prime) (_hR:0<R)
    (hC:p.Coprime R) (hm:m=p^e*R)
    (hLedger:n*sig m=m*Z)
    (hEq:Z*G p (e+d+1)=W*p^d*G p (e+1)):
    n*sig (m*p^d)=(m*p^d)*W:=by
  have hM:m*p^d=p^(e+d)*R:=by rw [hm,pow_add];ring
  have hs:sig m=G p (e+1)*sig R:=by rw [hm,sigmul (hC.pow_left _),gpow hp]
  have hs':sig (m*p^d)=G p (e+d+1)*sig R:=by rw [hM,sigmul (hC.pow_left _),gpow hp]
  rw [hs,hm] at hLedger
  rw [hs',hM]
  have hG:0<G p (e+1):=Gpos _ _ (by omega)
  apply Nat.eq_of_mul_eq_mul_right hG
  calc
    _=n*(G p (e+1)*sig R)*G p (e+d+1):=by ring
    _=(p^e*R*Z)*G p (e+d+1):=by rw [hLedger]
    _=p^e*R*(Z*G p (e+d+1)):=by ring
    _=p^e*R*(W*p^d*G p (e+1)):=by rw [hEq]
    _=(p^(e+d)*R*W)*G p (e+1):=by rw [pow_add];ring

theorem extend {n m Z k p e d W R:ℕ} (hn:0<n)
    (h:RevisitPaidWalk.Walk n m Z k) (hp:p.Prime) (hd:0<d)
    (hR:0<R) (hC:p.Coprime R) (hm:m=p^e*R)
    (hPay:p^d∣Z)
    (hEq:Z*G p (e+d+1)=W*p^d*G p (e+1)):
    RevisitPaidWalk.Walk n (m*p^d) W (k+1):=by
  obtain ⟨_,hZ,hLedger,_,_⟩:=RevisitPaidWalk.invariants hn h
  exact RevisitPaidWalk.Walk.step h hp hd hPay (stock_increase hp.two_le hd hZ hEq)
    (ledger_step hp hR hC hm hLedger hEq)

#print axioms growth
#print axioms extend
end RevisitPaidTransition
