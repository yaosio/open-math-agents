import RevisitFreshBarrier
namespace RevisitFreshTransfer
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 9000000

/-- If the cleared target's numerator is completely available,
every fresh residual prime must belong to that numerator.
Otherwise buy the fresh prime, then immediately discharge the
new q-stock using the still-free q-row, reaching a strictly
larger one-defect state. -/
theorem fresh_must_fund_cleared_row {n M W p q r:ℕ} (hn:0<n) (h:Reach n M W)
    (hq:q.Prime) (hr:r.Prime) (hQ:v q W=0)
    (hFresh:¬r∣M) (hStock:r∣W)
    (hFree:G q (v q M+1)∣W)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p q Z→Z≤W):
    r∣G q (v q M+1):=by
  obtain ⟨hrp,hrq,hR1,hQR⟩:=RevisitFreshBarrier.fresh_barrier hn h hq hr hQ hFresh hStock hMax
  obtain ⟨hM,hW,_,_,_⟩:=invariant hn h
  by_contra! hNo
  have hRC:r.Coprime M:=(hr.coprime_iff_not_dvd).mpr hFresh
  let V:=(W/r)*(r+1)
  have hU:0<W/r:=Nat.div_pos (Nat.le_of_dvd hW hStock) hr.pos
  have hVr:W/r*r=W:=Nat.div_mul_cancel hStock
  have hGrow:W<V:=by unfold V;rw [mul_add,mul_one,hVr];omega
  have hV:0<V:=hW.trans hGrow
  have hRow:W*G r (0+1+1)=V*r^1*G r (0+1):=by
    have hG1:G r 1=1:=by simp [G]
    have hG2:G r 2=r+1:=by simp [G,Finset.sum_range_succ,add_comm]
    rw [show (0+1+1:ℕ)=2 by decide,show (0+1:ℕ)=1 by decide,hG1,hG2,pow_one,mul_one]
    unfold V
    calc
      _=(W/r*r)*(r+1):=by rw [hVr]
      _=_:=by ring
  have hReach:Reach n (M*r) V:=by
    have hh:Edge M W (M*r) V:=⟨r,0,1,M,hr,by decide,hM,hRC,by simp,by simp,by simp,by simpa using hStock,hRow⟩
    exact Reach.up h hh
  have hC:(G q (v q M+1)).Coprime r:=((hr.coprime_iff_not_dvd).mpr hNo).symm
  have hD:G q (v q M+1)∣(W/r)*r:=by rwa [hVr]
  have hUfree:G q (v q M+1)∣W/r:=hC.dvd_of_dvd_mul_right hD
  have hVG:G q (v q M+1)∣V:=hUfree.trans (dvd_mul_right _ _)
  have hSame:v q (M*r)=v q M:=by
    rw [v_mul hM hr.pos]
    have h0:v q r=0:=Nat.factorization_eq_zero_of_not_dvd (by
      intro h
      exact hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp h).symm)
    rw [h0,add_zero]
  have hGate:∀j:ℕ,G q (v q (M*r)+1)∣V*G q j↔1∣j:=by
    intro j
    rw [hSame]
    exact iff_of_true (hVG.trans (dvd_mul_right _ _)) (one_dvd _)
  have hQV:q∣V:=by unfold V;exact hQR.trans (dvd_mul_left _ _)
  have hQpos:0<v q V:=hq.factorization_pos_of_dvd hV.ne' hQV
  obtain ⟨Y,hRY,hY,hCap,hO⟩:=row_jump hn hReach hq hQpos (one_dvd _) hGate (one_dvd _) (le_rfl : v q V≤v q V)
  have hQzero:v q Y=0:=by omega
  have hLe:=hMax _ Y hRY (Or.inr hQzero)
  omega

#print axioms fresh_must_fund_cleared_row
end RevisitFreshTransfer
