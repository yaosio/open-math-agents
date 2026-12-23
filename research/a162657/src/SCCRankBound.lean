import CyclicRankBound
import ExactResidualWitness
namespace SCCRankBound
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicRankBound
set_option maxHeartbeats 10000000

/-- A source-removal ordering of coprime prime blocks of rank at most K.
Each first block gets no credit from any later block, but its internal
prime-to-prime credit graph may have arbitrary directed cycles. A finite
credit graph whose SCCs have rank at most K admits just this ordering. -/
inductive Bank (K:ℕ):ℕ→Prop
  | empty : Bank K 1
  | first {H T:ℕ} (hH:1<H) (hCard:H.primeFactors.card≤K) (hT:Bank K T)
      (hC:H.Coprime T) (hQuiet:H.Coprime (sig T)) :Bank K (H*T)

theorem positive {K R} (hB:Bank K R):0<R:=by
  induction hB with
  | empty => decide
  | first hH hCard hT hC hQuiet ih => exact Nat.mul_pos (by omega) ih

/-- The first SCC must be paid by current external stock together with
its own numerator: credit from later SCCs is absent. -/
theorem first_paid_block {F H T:ℕ} (hF:0<F) (hH:0<H) (hT:0<T)
    (hC:H.Coprime T) (hQuiet:H.Coprime (sig T)) (hPay:Den (H*T)∣F):Den H∣F := by
  have hD:H*T∣F*sig (H*T):=(ResidualPoweredCoupon.paid_iff (Nat.mul_pos hH hT) hF).mp hPay
  rw [sigmul hC,←mul_assoc] at hD
  have hDH:H∣(F*sig H)*sig T:=(dvd_mul_right _ _).trans hD
  exact (ResidualPoweredCoupon.paid_iff hH hF).mpr (hQuiet.dvd_of_dvd_mul_right hDH)

theorem extend_ordered {F K T:ℕ} (hF:0<F) (hK:0<K) (hB:Bank K T):
    ∀ {R Z N:ℕ},CyclicBlockWalk.Walk F K R Z N → R.Coprime T → Den T∣Z →
      ∃Z' N',CyclicBlockWalk.Walk F K (R*T) Z' N' := by
  induction hB with
  | empty => intro R Z N hP hC hPay;exact ⟨Z,N,by simpa using hP⟩
  | @first H T hH hCard hT hC hQuiet ih =>
    intro R Z N hP hRC hPay
    have hZ:0<Z:=(CyclicBlockWalk.invariant hF hK hP).2.1
    have hHp:0<H:=by omega
    have hTp:=positive hT
    have hPayH:=first_paid_block hZ hHp hTp hC hQuiet hPay
    have hD:H∣Z*sig H:=(ResidualPoweredCoupon.paid_iff hHp hZ).mp hPayH
    let Z':=Z*sig H/H
    have hEq:Z'*H=Z*sig H:=Nat.div_mul_cancel hD
    have hRCH:R.Coprime H:=hRC.of_dvd_right (dvd_mul_right _ _)
    have hRCT:R.Coprime T:=hRC.of_dvd_right (dvd_mul_left _ _)
    have hStep:=CyclicBlockWalk.Walk.next hP hH hCard hRCH hEq
    have hTail:Den T∣Z':=(ResidualPoweredCoupon.append_iff hZ hHp hTp hC hPayH).mp hPay
    obtain ⟨Z'',N'',hFinal⟩:=ih hStep (hRCT.mul_left hC) hTail
    exact ⟨Z'',N'',by simpa [mul_assoc] using hFinal⟩

/-- Every paid bank whose strongly connected components have bounded
prime rank K has absolute total rank bound depending only on F,K, not
on the number of SCCs or on their exponents. -/
theorem paid_rank_bound {F K R:ℕ} (hF:0<F) (hK:0<K) (hB:Bank K R) (hPay:Den R∣F):
    R.primeFactors.card≤rankCap F K := by
  obtain ⟨Z,N,hP⟩:=extend_ordered hF hK hB (CyclicBlockWalk.Walk.start (F:=F) (K:=K)) (Nat.coprime_one_left R) hPay
  simp only [one_mul] at hP
  exact (CyclicRankBound.bounds hF hK hP).2.1

/-- In particular, in A162657 the total number of prime factors of any
exact witness with bounded SCC rank K is bounded explicitly in n,K. -/
theorem denominator_rank_bound {n K m:ℕ} (hn:0<n) (hK:0<K) (hB:Bank K m) (hDen:Den m=n):m.primeFactors.card≤rankCap n K :=
  paid_rank_bound hn hK hB (by rw [hDen])

#print axioms first_paid_block
#print axioms paid_rank_bound
#print axioms denominator_rank_bound
end SCCRankBound
