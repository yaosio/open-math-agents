import OneCarrierCore
namespace LocalDenominatorCredits
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 7000000

/-- An exponent-one prime factor contributes its full shifted-prime
valuation to the numerator, without any approximation. -/
theorem count_credits {m p:ℕ} (hm:0<m) :
    ∑q∈m.primeFactors.filter (fun q=>m.factorization q=1),v p (q+1) ≤ v p (sig m) := by
  classical
  let U:=m.primeFactors
  have hU:PrimeSet U:=fun q hq=>Nat.prime_of_mem_primeFactors hq
  have hprod:PowProd U m.factorization=m:=(Nat.prod_primeFactors_pow_factorization hm.ne').symm
  have hSig:sig m=∏q∈U,G q (m.factorization q+1):=by
    have hh:=congrArg sig hprod
    rw [sigma_product hU] at hh
    exact hh.symm
  rw [hSig]
  change ∑q∈U.filter (fun q=>m.factorization q=1),(q+1).factorization p≤
    (∏q∈U,G q (m.factorization q+1)).factorization p
  rw [Nat.factorization_prod_apply (fun q hq=>(Gpos _ _ (by omega)).ne')]
  calc
    _ = ∑q∈U.filter (fun q=>m.factorization q=1),(G q (m.factorization q+1)).factorization p:=by
      apply sum_congr rfl
      intro q hq
      rw [(mem_filter.mp hq).2]
      simp [G,Finset.sum_range_succ,add_comm]
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

/-- If the reduced denominator retains a prime p, its exponent in m
strictly exceeds the sum of all exponent-one source charges. This is
the exact elementary inequality behind the counting argument. -/
theorem retained_prime {m p:ℕ} (hm:0<m) (hp:0<v p (Den m)):
    (∑q∈m.primeFactors.filter (fun q=>m.factorization q=1),v p (q+1))<v p m:=by
  have h0:=count_credits (p:=p) hm
  rw [den_v hm (sig_pos hm) p] at hp
  omega

#print axioms count_credits
#print axioms retained_prime
end LocalDenominatorCredits
