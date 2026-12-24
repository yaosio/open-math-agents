import RevisitStockStabilization
namespace RevisitWeightedStock
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitStockStabilization
set_option maxHeartbeats 12000000

/-- Beyond the prime-to-library activation threshold, increasing the
source length by more powers of p preserves not merely the available
primes, but every available exponent at a different helper prime. -/
theorem weighted_stock_stable {q p r D k j:ℕ}
    (hq:q.Prime) (hp:p.Prime) (hr:r.Prime) (hne:q≠r) (hrp:r≠p)
    (hD:0<D) (hK:v p (r*r.totient)≤k):
    v r (G q (D*p^(k+j)))=v r (G q (D*p^k)):=by
  obtain ⟨g,hg,hGate,hCarry⟩:=RevisitRankNeutral.exact_return hq hr hne
  have hPos:0<D*p^k:=Nat.mul_pos hD (pow_pos hp.pos _)
  have hPos':0<D*p^(k+j):=Nat.mul_pos hD (pow_pos hp.pos _)
  have hSt:=source_stock_stable (j:=j) hq hp hr hne hD hK
  by_cases h:r∣G q (D*p^k)
  · have h1:g∣D*p^k:=(hGate _).mp h
    have h2:g∣D*p^(k+j):=(hGate _).mp (hSt.mpr h)
    have hDiv:(D*p^(k+j))/g=((D*p^k)/g)*p^j:=by
      apply Nat.eq_of_mul_eq_mul_left (by omega:0<g)
      rw [Nat.mul_div_cancel' h2,←mul_assoc,Nat.mul_div_cancel' h1,pow_add,mul_assoc]
    have hQ:0<(D*p^k)/g:=Nat.div_pos (Nat.le_of_dvd hPos h1) (by omega)
    rw [hCarry _ hPos' h2,hCarry _ hPos h1,hDiv,v_mul hQ (pow_pos hp.pos _),v_qpow hp,if_neg hrp,add_zero]
  · change (G q (D*p^(k+j))).factorization r=(G q (D*p^k)).factorization r
    rw [Nat.factorization_eq_zero_of_not_dvd h,
      Nat.factorization_eq_zero_of_not_dvd (fun hh=>h (hSt.mp hh))]

#print axioms weighted_stock_stable
end RevisitWeightedStock
