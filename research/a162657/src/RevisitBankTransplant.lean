import RevisitTransferBarrier
namespace RevisitBankTransplant
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 12000000

/-- Replay an arbitrary monotone paid row walk in a larger
paid state if the final bank is coprime to the old witness.
All prefix witnesses divide the final bank; hence every
changed row is disjoint from the existing witness. Scaling
the bank's initial stock by t preserves every ledger step. -/
theorem transplant {B F V k:ℕ} {n M t:ℕ}
    (hn:0<n) (h:RevisitCanonicalWalk.Walk true F B V k)
    (hOld:Reach n M (t*F)) (hC:M.Coprime B):
    Reach n (M*B) (t*V):=by
  have hM:0<M:=(invariant hn hOld).1
  induction h with
  | start=>simpa using hOld
  | @step m Z k p e d R W h hp hd hR hCR hm hPay hEq hDiv ih=>
    have hMC:M.Coprime m:=hC.of_dvd_right (dvd_mul_right _ _)
    have hMP:M.Coprime p:=hC.of_dvd_right ((dvd_pow_self _ hd.ne').trans (dvd_mul_left _ _))
    have hPrev:=ih hMC
    have hOther:p.Coprime (M*R):=hMP.symm.mul_right hCR
    have hMForm:M*m=p^e*(M*R):=by rw [hm];ring
    have hStock:p^d∣t*Z:=hPay.trans (dvd_mul_left _ _)
    have hEq':(t*Z)*G p (e+d+1)=(t*W)*p^d*G p (e+1):=by
      calc
        _=t*(Z*G p (e+d+1)):=by ring
        _=t*(W*p^d*G p (e+1)):=by rw [hEq]
        _=_:=by ring
    exact Reach.up hPrev ⟨p,e,d,M*R,hp,hd,Nat.mul_pos hM hR,hOther,hMForm,by ring,hDiv rfl,hStock,hEq'⟩

/-- A funded integer-abundancy bank with a paid monotone
construction multiplies residual by its index when transplanted
to any coprime paid witness with enough stock. -/
theorem multiply_stock {n M Z F H K k:ℕ} (hn:0<n)
    (h:Reach n M Z) (hBank:RevisitCanonicalWalk.Walk true F H (F*K) k)
    (hC:M.Coprime H) (hPay:F∣Z):
    Reach n (M*H) (Z*K):=by
  obtain ⟨t,ht⟩:=hPay
  have hOld:Reach n M (t*F):=by rw [mul_comm,←ht];exact h
  have hNew:=transplant hn hBank hOld hC
  have he:t*(F*K)=Z*K:=by rw [ht];ring
  rwa [he] at hNew

#print axioms transplant
#print axioms multiply_stock
end RevisitBankTransplant
