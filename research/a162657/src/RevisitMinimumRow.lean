import RevisitRowInterval
namespace RevisitMinimumRow
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformPoweredDescendantSteering
set_option maxHeartbeats 9000000

/-- The least row length minimizes every other prime's credit
simultaneously over the entire feasible row interval.
The reverse update returns p-stock and consumes only a divisor
of the existing residual, never creating any other stock. -/
theorem minimum_ledger {p L g Z:ℕ} (hg:0<g) (hgL:g∣L)
    (hGate:∀j:ℕ,G p L∣Z*G p j↔g∣j):
    ∃C U:ℕ, G p L=C*G p g ∧ Z=C*U ∧
      Z*p^(L-g)*G p g=(U*p^(L-g))*G p L:=by
  have hDiv:G p g∣G p L:=by
    obtain ⟨k,hk⟩:=hgL
    rw [hk]
    exact period_funding (dvd_refl _)
  obtain ⟨C,hC⟩:=hDiv
  have hStock:G p L∣Z*G p g:=(hGate g).mpr (dvd_refl _)
  obtain ⟨U,hU⟩:=hStock
  have hCZ:Z=C*U:=by
    apply Nat.eq_of_mul_eq_mul_right (Gpos p g hg)
    rw [hU,hC];ring
  refine ⟨C,U,by rw [hC,mul_comm],hCZ,?_⟩
  rw [hCZ,hC]
  ring

/-- All protected targets other than the row prime stay clear
under the minimum-row operation, with no neutral period budget. -/
theorem minimum_preserves {p L g Z n:ℕ} (hg:0<g) (hgL:g∣L)
    (hGate:∀j:ℕ,G p L∣Z*G p j↔g∣j) (hC:n.Coprime p):
    ∃W:ℕ,Z*p^(L-g)*G p g=W*G p L ∧ Nat.gcd n W∣Nat.gcd n Z:=by
  obtain ⟨C,U,hC',hZ,hEq⟩:=minimum_ledger hg hgL hGate
  refine ⟨U*p^(L-g),hEq,?_⟩
  apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
  have hD:Nat.gcd n (U*p^(L-g))∣U*p^(L-g):=Nat.gcd_dvd_right _ _
  have hN:Nat.gcd n (U*p^(L-g))∣n:=Nat.gcd_dvd_left _ _
  have hCp:(Nat.gcd n (U*p^(L-g))).Coprime (p^(L-g)):=(hC.pow_right _).of_dvd_left hN
  have hU:=hCp.dvd_of_dvd_mul_right hD
  rw [hZ]
  exact hU.trans (dvd_mul_left _ _)

/-- The minimum length is a simultaneous minimum of all
non-row prime valuations among any other feasible lengths. -/
theorem credit_minimum {p g K r:ℕ} (hK:0<K) (hgK:g∣K):
    v r (G p g)≤v r (G p K):=by
  have hD:G p g∣G p K:=by
    obtain ⟨j,hj⟩:=hgK
    rw [hj]
    exact period_funding (dvd_refl _)
  have hg:0<g:=by
    by_contra! hn
    have he:g=0:=by omega
    subst g
    have hzero:K=0:=by simpa using hgK
    omega
  exact (Nat.factorization_le_iff_dvd (Gpos p g hg).ne' (Gpos p K hK).ne').mpr hD r

#print axioms minimum_ledger
#print axioms minimum_preserves
#print axioms credit_minimum
end RevisitMinimumRow
