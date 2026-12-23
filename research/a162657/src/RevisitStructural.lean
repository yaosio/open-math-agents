import RevisitDecision
namespace RevisitStructural
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 9000000

/-- Multiplying the initial stock by t lifts every path exactly;
it changes no exponent counter and multiplies all residuals by t.
Thus induction on n reduces to absorbing the extra prime-stock
after (or during) a lifted path for a smaller target. -/
theorem scale {B:Bool} {n m Z k:ℕ} (h:RevisitCanonicalWalk.Walk B n m Z k) (t:ℕ):
    RevisitCanonicalWalk.Walk B (t*n) m (t*Z) k:=by
  induction h with
  | start=>exact RevisitCanonicalWalk.Walk.start
  | @step m Z k p e d R W h hp hd hR hC hm hPay hEq hDiv ih=>
    apply RevisitCanonicalWalk.Walk.step ih hp hd hR hC hm (dvd_mul_of_dvd_right hPay t) _ hDiv
    calc
      _=t*(Z*G p (e+d+1)):=by ring
      _=t*(W*p^d*G p (e+1)):=by rw [hEq]
      _=_:=by ring

/-- Any previously-unused prime in residual stock permits a move
of length one. No order or prime-distribution hypothesis. -/
theorem fresh_legal {m Z p:ℕ} (hp:p.Prime) (hNo:¬p∣m) (hPay:p∣Z):
    RevisitDecision.Legal m Z p 1:=by
  have hv:v p m=0:=Nat.factorization_eq_zero_of_not_dvd hNo
  have hG:G p 1=1:=by simp [G]
  unfold RevisitDecision.Legal RevisitDecision.D
  rw [hv,zero_add,hG,pow_one,Nat.div_self (by decide),mul_one]
  exact ⟨hp,by decide,dvd_refl _,hPay⟩

/-- A terminal state has residual support inside the prime support
of its witness. It cannot have any fresh payable prime. -/
theorem dead_residual_closed {n m Z k:ℕ} (_hn:0<n)
    (_h:RevisitCanonicalWalk.Walk true n m Z k)
    (hDead:∀p d:ℕ,¬RevisitDecision.Legal m Z p d):
    ∀p:ℕ,p.Prime→p∣Z→p∣m:=by
  intro p hp hP
  by_contra! hNo
  exact hDead p 1 (fresh_legal hp hNo hP)

/-- More strongly, if the paid state is terminal then the entire
divisor-sum support is inside the original prime support. Any
prime of sigma(m) outside m would be in Z and allow a fresh move. -/
theorem dead_sigma_closed {n m Z k:ℕ} (hn:0<n)
    (h:RevisitCanonicalWalk.Walk true n m Z k)
    (hDead:∀p d:ℕ,¬RevisitDecision.Legal m Z p d):
    (sig m).primeFactors⊆m.primeFactors:=by
  intro p hpM
  obtain ⟨hp,hPD,hS⟩:=Nat.mem_primeFactors.mp hpM
  obtain ⟨hm,hZ,hEq,_,_⟩:=RevisitPaidWalk.invariants hn (RevisitCanonicalWalk.to_paid hn h)
  have hD:p∣m*Z:=by rw [←hEq];exact dvd_mul_of_dvd_right hPD _
  rcases hp.dvd_mul.mp hD with hM|hZ'
  · exact Nat.mem_primeFactors.mpr ⟨hp,hM,hm.ne'⟩
  · exact Nat.mem_primeFactors.mpr ⟨hp,dead_residual_closed hn h hDead p hp hZ',hm.ne'⟩

#print axioms scale
#print axioms dead_sigma_closed
end RevisitStructural
