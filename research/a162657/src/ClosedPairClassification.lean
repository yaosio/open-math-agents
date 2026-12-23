import OddClosedPairImpossible
import DyadicCarryCore
namespace ClosedPairClassification
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000

/-- Every sigma-closed two-prime number involving 2 is an even
perfect number. This does not assume integer abundancy. -/
theorem even_closed {q a b:ℕ} (hq:q.Prime) (hq3:3≤q) (ha:0<a) (hb:0<b)
    (hS:(sig (2^a*q^b)).primeFactors⊆(2^a*q^b).primeFactors):
    b=1∧q+1=2^(a+1)∧sig (2^a*q^b)=2*(2^a*q^b):=by
  have hq2:q≠2:=by omega
  have hOdd:=hq.odd_of_ne_two hq2
  obtain ⟨A,B,hA,hB,hP,hQ⟩:=OddClosedPairImpossible.closed_pair_pure Nat.prime_two hq (by omega) ha hb hS
  have hG:G 2 (a+1)=2^(a+1)-1:=by simpa using G_sub_one 2 (a+1) (by decide:1≤2)
  have hTwo:0<2^(a+1):=pow_pos (by decide:0<2) _
  have hEq:q^A+1=2^(a+1):=by rw [←hP,hG];omega
  have hA1:A=1:=by
    by_contra! h
    exact RankThreeLinearClassification.no_mersenne_power hq3 hOdd (by omega) (by omega) hEq
  have hqForm:q+1=2^(a+1):=by simpa [hA1] using hEq
  have hDiv:2∣b+1:=(DyadicCarryCore.gate hOdd _).mp (by rw [hQ];exact dvd_pow_self 2 hB.ne')
  obtain ⟨k,hk⟩:=hDiv
  have hk0:0<k:=by omega
  have hG2:G q 2=q+1:=by simp [G,Finset.sum_range_succ,add_comm]
  have hSat:q^2%4=1:=by
    have hMod:=Nat.odd_iff.mp hOdd
    have h4:q%4=1∨q%4=3:=by omega
    rw [Nat.pow_mod]
    rcases h4 with h|h <;> simp [h]
  have hCarry:=DyadicCarryCore.exact_active_two (q:=q) (T:=2) (by decide) hk0 hSat
  rw [←hk,hQ,hG2,hqForm,v_qpow Nat.prime_two,v_qpow Nat.prime_two] at hCarry
  simp at hCarry
  have hk1:k=1:=by
    by_contra! h
    have hG':G q (b+1)=G q 2*G (q^2) k:=by rw [hk,G_times]
    have hD:2^(v 2 k)∣k:=(Nat.prime_two.pow_dvd_iff_le_factorization hk0.ne').mpr le_rfl
    have hBound:2^B≤(q+1)*k:=by
      rw [hCarry,pow_add,←hqForm]
      exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hk0 hD)
    have hQ2:2≤q^2:=by nlinarith
    have hGt:=OddClosedPairImpossible.geom_gt_len hQ2 (by omega :1<k)
    rw [hG2,hQ] at hG'
    have hBad:(q+1)*k<2^B:=by rw [hG'];exact Nat.mul_lt_mul_of_pos_left hGt (by omega)
    omega
  have hb1:b=1:=by omega
  refine ⟨hb1,hqForm,?_⟩
  rw [hb1,pow_one,sigmul (((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow_left _),
    gpow Nat.prime_two,sigprime hq,hG,hqForm]
  rw [show 2^(a+1)-1=q by omega,pow_succ]
  ring

#print axioms even_closed
end ClosedPairClassification
