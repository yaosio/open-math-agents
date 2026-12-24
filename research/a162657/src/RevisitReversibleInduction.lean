import RevisitReversibleWalk
namespace RevisitReversibleInduction
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 9000000

theorem scale_edge {m Z M W:ℕ} (h:Edge m Z M W) (t:ℕ):
    Edge m (t*Z) M (t*W):=by
  obtain ⟨p,e,d,R,hp,hd,hR,hC,hm,hM,hDiv,hPay,hEq⟩:=h
  refine ⟨p,e,d,R,hp,hd,hR,hC,hm,hM,hDiv,hPay.trans (dvd_mul_left _ _),?_⟩
  calc
    _=t*(Z*G p (e+d+1)):=by ring
    _=t*(W*p^d*G p (e+1)):=by rw [hEq]
    _=_:=by ring

/-- Scaling a paid path remains valid even with reverse moves. -/
theorem scale {n m Z:ℕ} (h:Reach n m Z) (t:ℕ):
    Reach (t*n) m (t*Z):=by
  induction h with
  | start=>exact Reach.start
  | up _ he ih=>exact Reach.up ih (scale_edge he t)
  | down _ he ih=>exact Reach.down ih (scale_edge he t)

/-- A minimal counterexample to reversible-path universality
has a reachable one-defect state for every target prime. -/
theorem one_defect {n m Z p:ℕ} (hp:p.Prime)
    (h:Reach n m Z) (hC:n.Coprime Z):
    Reach (p*n) m (p*Z)∧
      (∀ r : ℕ, r.Prime → r ∣ p*n → r ≠ p → ¬ r ∣ p*Z) := by
  refine ⟨scale h p,?_⟩
  intro r hr hd hne hBad
  have hRn:r∣n:=(hr.dvd_mul.mp hd).resolve_left (fun h=>hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))
  have hRZ:r∣Z:=(hr.dvd_mul.mp hBad).resolve_left (fun h=>hne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))
  exact ((hr.coprime_iff_not_dvd).mp (hC.of_dvd_left hRn)) hRZ

#print axioms scale
#print axioms one_defect
end RevisitReversibleInduction
