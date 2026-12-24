import RevisitRankNeutral
namespace RevisitStockStabilization
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformPoweredDescendantSteering
set_option maxHeartbeats 10000000

/-- Once the p-primary component of a divisor has been
supplied, increasing only the p exponent cannot repair
any missing prime-to-p component of divisibility. -/
theorem dvd_stable {g D p k j:ℕ} (hg:0<g) (hD:0<D) (hp:p.Prime)
    (hK:v p g≤k):
    g∣D*p^(k+j)↔g∣D*p^k:=by
  constructor
  · intro h
    have h1:0<D*p^(k+j):=Nat.mul_pos hD (pow_pos hp.pos _)
    have h0:0<D*p^k:=Nat.mul_pos hD (pow_pos hp.pos _)
    apply (Nat.factorization_le_iff_dvd hg.ne' h0.ne').mp
    intro r
    have hV: v r g≤v r (D*p^(k+j)):=(Nat.factorization_le_iff_dvd hg.ne' h1.ne').mpr h r
    change v r g≤v r (D*p^k)
    rw [v_mul hD (pow_pos hp.pos _),v_qpow hp]
    by_cases hr:r=p
    · subst r
      simp only [if_true]
      omega
    · rw [if_neg hr,add_zero]
      rw [v_mul hD (pow_pos hp.pos _),v_qpow hp,if_neg hr,add_zero] at hV
      exact hV
  · intro h
    exact h.trans (by rw [pow_add,←mul_assoc];exact dvd_mul_right _ _)

/-- In any bounded prime library, source-stock divisibility at
length D*p^k eventually stabilizes exactly. A return gate at
r divides r*phi(r), so only its bounded p-adic part matters.
This includes r dividing q-1; no primitive root assumption. -/
theorem source_stock_stable {q p r D k j:ℕ}
    (hq:q.Prime) (hp:p.Prime) (hr:r.Prime) (hne:q≠r) (hD:0<D)
    (hK:v p (r*r.totient)≤k):
    r∣G q (D*p^(k+j))↔r∣G q (D*p^k):=by
  obtain ⟨g,hg,hGate,_⟩:=RevisitRankNeutral.exact_return hq hr hne
  have hC:q.Coprime r:=(Nat.coprime_primes hq hr).mpr hne
  have hRD:r∣G q (r.totient*r):=geom_return hC
  have hGD:g∣r*r.totient:=by rw [mul_comm];exact (hGate _).mp hRD
  have hPos:0<r*r.totient:=Nat.mul_pos hr.pos (Nat.totient_pos.mpr hr.pos)
  have hg0:0<g:=by omega
  have hV:v p g≤v p (r*r.totient):=(Nat.factorization_le_iff_dvd hg0.ne' hPos.ne').mpr hGD p
  rw [hGate,hGate]
  exact dvd_stable hg0 hD hp (hV.trans hK)

theorem finite_library_stable {q p D k:ℕ} (hq:q.Prime) (hp:p.Prime) (hD:0<D)
    (S:Finset ℕ) (hS:∀r∈S,r.Prime∧r≠q)
    (hK:∀r∈S,v p (r*r.totient)≤k):
    ∀j:ℕ, S.filter (fun r=>r∣G q (D*p^(k+j)))=
      S.filter (fun r=>r∣G q (D*p^k)):=by
  intro j
  ext r
  simp only [mem_filter]
  constructor <;> rintro ⟨hr,hPay⟩
  · exact ⟨hr,(source_stock_stable hq hp (hS r hr).1 (hS r hr).2.symm hD (hK r hr)).mp hPay⟩
  · exact ⟨hr,(source_stock_stable hq hp (hS r hr).1 (hS r hr).2.symm hD (hK r hr)).mpr hPay⟩

#print axioms dvd_stable
#print axioms source_stock_stable
#print axioms finite_library_stable
end RevisitStockStabilization
