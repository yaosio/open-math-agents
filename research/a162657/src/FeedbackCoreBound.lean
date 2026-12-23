import FactorialPoweredBound
namespace FeedbackCoreBound
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 8000000

/-- A fixed feedback core K need not be paid independently. Ignoring its
own debt, the full numerator of K is an upper funding stock for the
remaining odd acyclic core H. Thus all powered descendants outside K
have an absolute finite bound, regardless of their number. -/
theorem acyclic_complement_paid {F K H:ℕ} (hF:0<F) (hK:0<K) (hH:0<H)
    (hC:K.Coprime H) (hPay:Den (K*H)∣F):Den H∣F*sig K := by
  have hEq:K*H∣F*sig (K*H):=(ResidualPoweredCoupon.paid_iff (Nat.mul_pos hK hH) hF).mp hPay
  rw [sigmul hC,←mul_assoc] at hEq
  exact (ResidualPoweredCoupon.paid_iff hH (Nat.mul_pos hF (sig_pos hK))).2 ((dvd_mul_left _ _).trans hEq)

theorem complement_dvd_factorial {F K H:ℕ} (hF:0<F) (hK:0<K)
    (hC:K.Coprime H) (hB:AcyclicPoweredBank.Bank H) (hPay:Den (K*H)∣F):
    H∣((F*sig K)^2).factorial :=
  FactorialPoweredBound.bank_dvd_factorial (Nat.mul_pos hF (sig_pos hK)) hB
    (acyclic_complement_paid hF hK (AcyclicPoweredBank.bank_pos hB) hC hPay)

theorem sig_le_sq {K:ℕ} (hK:0<K):sig K≤K^2 := by
  have hSub:K.divisors⊆Icc 1 K:=by
    intro d hd
    have hD: d∣K:=(Nat.mem_divisors.mp hd).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hD hK,Nat.le_of_dvd hK hD⟩
  have hCard:K.divisors.card≤K:=by
    have hh:=card_le_card hSub
    simpa using hh
  unfold sig
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  calc
    _ ≤ ∑ d∈K.divisors,K := sum_le_sum fun d hd=>(mem_Icc.mp (hSub hd)).2
    _ = K.divisors.card*K := by simp
    _ ≤ K^2 := by rw [pow_two];exact Nat.mul_le_mul_right K hCard

/-- A finite (unrestricted rank outside the feedback core) search bound
for all paid banks admitting a feedback core K of size at most C.
K may include 2 and arbitrary powers; H must be odd and acyclic. -/
theorem bounded_feedback {F K H C:ℕ} (hF:0<F) (hK:0<K) (hKC:K≤C)
    (hC:K.Coprime H) (hB:AcyclicPoweredBank.Bank H) (hPay:Den (K*H)∣F):
    H∣((F*C^2)^2).factorial ∧ K*H≤C*((F*C^2)^2).factorial := by
  have hSig:sig K≤C^2:=(sig_le_sq hK).trans (Nat.pow_le_pow_left hKC _)
  have hFbound:(F*sig K)^2≤(F*C^2)^2:=Nat.pow_le_pow_left (Nat.mul_le_mul_left F hSig) _
  have hD: H∣((F*C^2)^2).factorial:=(complement_dvd_factorial hF hK hC hB hPay).trans (Nat.factorial_dvd_factorial hFbound)
  exact ⟨hD,Nat.mul_le_mul hKC (Nat.le_of_dvd (Nat.factorial_pos _) hD)⟩

#print axioms acyclic_complement_paid
#print axioms complement_dvd_factorial
#print axioms bounded_feedback
end FeedbackCoreBound
