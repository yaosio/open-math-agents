import OddPoweredIntegralBound
namespace UnshiftedGateBarrier
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 5000000

/-- At q+1=2p the original length-two return has at most a factor-two
outside stock after excluding the target p. No positive p-credit gate
bank can use only one powered odd row and a squarefree binary factor
when p>8, regardless of how many squarefree odd rows are included. -/
theorem no_small_rank_bank {S:Finset ℕ} {p q r e b j D U:ℕ}
    (hp:p.Prime) (hp8:8<p) (hqForm:q+1=2*p)
    (hr:r.Prime) (hr3:3≤r) (hS:PrimeSet S) (hOdd:∀s∈S,3≤s)
    (hrS:r∉S) (hb:b≤1) (hj:0<j) (hU:0<U) (hD:0<D)
    (hDC:D.Coprime p) (hPay:D∣G q 2) :
    sig ((2^b*r^e)*BaseProd S)*D≠p^j*U*((2^b*r^e)*BaseProd S):=by
  intro h
  have hStock:D∣2*p:=by simpa [G,Finset.sum_range_succ,add_comm,hqForm] using hPay
  have hTwo:D∣2:=hDC.dvd_of_dvd_mul_right hStock
  have hLe:=Nat.le_of_dvd (by decide :0<2) hTwo
  have hK:0<p^j*U:=Nat.mul_pos (pow_pos hp.pos _) hU
  have hpK:p≤p^j*U:=by
    calc
      p=p^1:=by simp
      _≤p^j:=Nat.pow_le_pow_right hp.pos hj
      _≤_:=Nat.le_mul_of_pos_right _ hU
  have hCase:D=1∨D=2:=by omega
  rcases hCase with rfl|rfl
  · have hcap:=OddPoweredIntegralBound.integral_cap hr hr3 hS hOdd hrS hb hK (by simpa using h)
    omega
  · have hcap:=OddPoweredIntegralBound.half_integral_cap hr hr3 hS hOdd hrS hb hK (by simpa [mul_comm (sig ((2^b*r^e)*BaseProd S)) 2] using h)
    omega
#print axioms no_small_rank_bank
end UnshiftedGateBarrier
