import RevisitClosedEscape
namespace RevisitReverseTransfer
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 8000000

/-- An inverse doubling retracts an entire half-row, exchanging
the funded plus-one factor for the corresponding prime power.
This is a cofactor-free reverse move and may transfer the
only defect before subsequent decreases discharge it. -/
theorem reverse_double {n r k R U:ℕ} (hr:r.Prime) (hk:0<k)
    (hR:0<R) (hC:r.Coprime R)
    (h:Reach n (r^(2*k-1)*R) ((r^k+1)*U)):
    Reach n (r^(k-1)*R) (r^k*U):=by
  have hK:k-1+1=k:=by omega
  have hG:G r (2*k)=G r k*(r^k+1):=by
    rw [two_mul,Gadd]
    ring
  have hE:Edge (r^(k-1)*R) (r^k*U) (r^(2*k-1)*R) ((r^k+1)*U):=by
    refine ⟨r,k-1,k,R,hr,hk,hR,hC,rfl,?_,?_,dvd_mul_right _ _,?_⟩
    · rw [show 2*k-1=k-1+k by omega,pow_add];ring
    · rw [hK]
    · rw [show k-1+k+1=2*k by omega,hK,hG]
      ring
  exact Reach.down h hE

/-- If the plus-one factor contains all of the other target's
residual credit, retracting the cleared row transfers the
defect exactly, with new valuation k and no other target debt.
This is a valid strategy even when no fresh stock prime exists. -/
theorem reverse_defect_transfer {n t p k R U:ℕ} (hn:0<n)
    (ht:t.Prime) (hp:p.Prime) (hne:p≠t) (hk:0<k)
    (hR:0<R) (hC:t.Coprime R)
    (h:Reach n (t^(2*k-1)*R) ((t^k+1)*U))
    (hT:v t ((t^k+1)*U)=0) (hP:v p U=0):
    Reach n (t^(k-1)*R) (t^k*U)∧v p (t^k*U)=0∧v t (t^k*U)=k:=by
  have hW:0<(t^k+1)*U:=(invariant hn h).2.1
  have hU:0<U:=by
    by_contra! hNo
    have hz:U=0:=by omega
    rw [hz,mul_zero] at hW
    omega
  have hTU:v t U=0:=by rw [v_mul (by omega) hU] at hT;omega
  refine ⟨reverse_double ht hk hR hC h,?_,?_⟩
  · rw [v_mul (pow_pos ht.pos _) hU,v_qpow ht,if_neg hne,hP,zero_add]
  · rw [v_mul (pow_pos ht.pos _) hU,v_qpow ht,if_pos rfl,hTU,add_zero]

#print axioms reverse_double
#print axioms reverse_defect_transfer
end RevisitReverseTransfer
