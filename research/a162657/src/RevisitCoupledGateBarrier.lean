import RevisitTransferBarrier
import RevisitCoupledBarrier
namespace RevisitCoupledGateBarrier
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 10000000

/-- Every reachable state above a one-clear maximum must have
a positive residual at the specified target and a lock that
does not divide that residual exponent. -/
theorem higher_gate_obstruction {n p t W M V g:ℕ}
    (hn:0<n) (ht:t.Prime) (h:Reach n M V) (hBig:W<V)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W)
    (_hg:0<g) (hgL:g∣v t M+1)
    (hGate:∀j:ℕ,G t (v t M+1)∣V*G t j↔g∣j):
    0<v t V∧¬g∣v t V:=by
  have hV:0<v t V:=by
    by_contra! hNo
    have hz:v t V=0:=by omega
    exact (not_le_of_gt hBig) (hMax M V h (Or.inr hz))
  refine ⟨hV,?_⟩
  intro hd
  obtain ⟨Y,hRY,hY,hCap,_⟩:=row_jump hn h ht hV hgL hGate hd (le_rfl:v t V≤v t V)
  have hz:v t Y=0:=by omega
  have hBound:=hMax _ Y hRY (Or.inr hz)
  omega

/-- General coupled exchange restriction. Even consumption of
factors of the old geometric numerator is allowed provided
the residual common factor K still funds the old lock.
If the exchange leaves the cleared target row unchanged, its
new credit cannot be a multiple of the old gate. -/
theorem coupled_gate_obstruction {n p t m M D E K g:ℕ}
    (hn:0<n) (ht:t.Prime) (hK:0<K) (hBig:D<E)
    (h:Reach n m (D*K)) (hUp:Reach n M (E*K))
    (hT:v t (D*K)=0) (hSame:v t m=v t M)
    (hKept:G t (v t m+1)∣K*G t g)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤D*K):
    ¬g∣v t E:=by
  have hOld:=invariant hn h
  have hNew:=invariant hn hUp
  have hE0:0<E:=by omega
  have hD0:0<D:=by
    by_contra! hh
    have hz:D=0:=by omega
    rw [hz,zero_mul] at hOld
    omega
  have hK0:v t K=0:=by rw [v_mul hD0 hK] at hT;omega
  have hV:v t (E*K)=v t E:=by rw [v_mul hE0 hK,hK0,add_zero]
  have hGrow:D*K<E*K:=Nat.mul_lt_mul_of_pos_right hBig hK
  obtain ⟨g',hg',hg'L,hGate'⟩:=RevisitLockedGate.exists_locked_gate (Z:=E*K) ht (show 0<v t M+1 by omega)
  have hg'g:g'∣g:=by
    apply (hGate' g).mp
    rw [←hSame]
    exact hKept.trans ⟨E,by ring⟩
  have hOb:=higher_gate_obstruction hn ht hUp hGrow hMax hg' hg'L hGate'
  intro hDiv
  exact hOb.2 (by rw [hV];exact hg'g.trans hDiv)

/-- The obstruction can be stated without choosing the gate:
the old numerator cannot be financed by the common residual
and the geometric factor corresponding to all new credit. -/
theorem exact_coupled_obstruction {n p t m M D E K:ℕ}
    (hn:0<n) (ht:t.Prime) (hK:0<K) (hBig:D<E)
    (h:Reach n m (D*K)) (hUp:Reach n M (E*K))
    (hT:v t (D*K)=0) (hSame:v t m=v t M)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤D*K):
    ¬G t (v t m+1)∣K*G t (v t E):=by
  intro hPaid
  exact coupled_gate_obstruction (g:=v t E) hn ht hK hBig h hUp hT hSame hPaid hMax (dvd_refl _)

#print axioms higher_gate_obstruction
#print axioms coupled_gate_obstruction
#print axioms exact_coupled_obstruction
end RevisitCoupledGateBarrier
