import RoughTargetExact
namespace RoughQuietSmallPrimes
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 6000000

/-- A length avoiding every prime up to the support maximum is quiet for
all geometric rows on that support. The least return gate divides q(q-1). -/
theorem quiet_of_small_prime_avoidance {S:Finset ℕ} (hS:PrimeSet S)
    {s L B:ℕ} (hs:s∈S) (hL:0<L) (hB:∀q∈S,q≤B)
    (hAvoid:∀ r : ℕ, r.Prime → r ≤ B → ¬ r ∣ L) : QuietAt S s L := by
  apply quiet_of_no_other hS hL
  intro q hq hqs hDiv
  have hqp:=hS q hq
  have hsp:=hS s hs
  obtain ⟨d,hd,hGate⟩:=OneCarrierWindow.exact_gate hsp hqp hqs.symm
  have hD:d∣L:=(hGate L).mp hDiv
  have hDQ:d∣q.totient*q:=(hGate _).mp (geom_return ((Nat.coprime_primes hsp hqp).mpr hqs.symm))
  let r:=d.minFac
  have hr:r.Prime:=Nat.minFac_prime (by omega)
  have hrD:r∣d:=Nat.minFac_dvd _
  have hrQ:r∣q.totient*q:=hrD.trans hDQ
  have hrB:r≤B:=by
    rcases hr.dvd_mul.mp hrQ with h1|h2
    · exact (Nat.le_of_dvd (Nat.totient_pos.mpr hqp.pos) h1).trans (Nat.totient_le q |>.trans (hB q hq))
    · exact (Nat.le_of_dvd hqp.pos h2).trans (hB q hq)
  exact hAvoid r hr hrB (hrD.trans hD)

/-- Any uniform gap bound for B-rough positive integers gives the
corresponding quiet-window bound, without the factorial loss. -/
theorem window_from_rough_gaps {S:Finset ℕ} (hS:PrimeSet S) {B K:ℕ}
    (hB:∀q∈S,q≤B)
    (hGap:∀x:ℕ,∃j:ℕ,0<j ∧ j≤K ∧ ∀ r : ℕ, r.Prime → r ≤ B → ¬ r ∣ (x+j+1)):
    ∀p∈S,∀x:ℕ,∃j:ℕ,0<j ∧ j≤K ∧ QuietAt S p (x+j+1) := by
  intro p hp x
  obtain ⟨j,hj,hK,hjR⟩:=hGap x
  exact ⟨j,hj,hK,quiet_of_small_prime_avoidance hS hp (by omega) hB hjR⟩

#print axioms quiet_of_small_prime_avoidance
#print axioms window_from_rough_gaps
end RoughQuietSmallPrimes
