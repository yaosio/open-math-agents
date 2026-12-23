import RevisitStructural
namespace RevisitInduction
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000

/-- At a minimal counterexample, every prime divisor yields a
reachable one-defect state from an accepted smaller denominator.
All target primes other than the newly-added p are already clear. -/
theorem one_defect {B:Bool} {n m Z k p:ℕ} (hp:p.Prime)
    (h:RevisitCanonicalWalk.Walk B n m Z k) (hC:n.Coprime Z):
    RevisitCanonicalWalk.Walk B (p*n) m (p*Z) k ∧
      (∀ r : ℕ, r.Prime → (r ∣ p*n) → (r ≠ p) → ¬ r ∣ p*Z):=by
  refine ⟨RevisitStructural.scale h p,?_⟩
  intro r hr hD hNe hPay
  have hRn:r∣n:=(hr.dvd_mul.mp hD).resolve_left (fun h=>hNe ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))
  have hRZ:r∣Z:=(hr.dvd_mul.mp hPay).resolve_left (fun h=>hNe ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))
  have hh:r.Coprime Z:=hC.of_dvd_left hRn
  exact ((hr.coprime_iff_not_dvd).mp hh) hRZ

/-- Unit induction step: if a target prime's old sigma row is
entirely unused at some accepted endpoint, its exponent may be
increased by one whenever the next row is quiet. This provides
a precise sufficient condition on smaller-denominator witnesses. -/
theorem unit_extend {B:Bool} {n m Z k p e R:ℕ} (_hn:0<n) (hp:p.Prime)
    (h:RevisitCanonicalWalk.Walk B n m Z k) (hAccept:n.Coprime Z)
    (hPN:p∣n) (hR:0<R) (hC:p.Coprime R) (hm:m=p^e*R)
    (hUnused:G p (e+1)∣Z) (hQuiet:n.Coprime (G p (e+2))):
    ∃W:ℕ,RevisitCanonicalWalk.Walk B (p*n) (m*p) W (k+1)∧(p*n).Coprime W:=by
  let U:=Z/G p (e+1)
  let W:=U*G p (e+2)
  have hU:U*G p (e+1)=Z:=Nat.div_mul_cancel hUnused
  have hD:U∣Z:=⟨G p (e+1),hU.symm⟩
  have hUn:n.Coprime U:=hAccept.of_dvd_right hD
  have hW:n.Coprime W:=hUn.mul_right hQuiet
  have hPW:p.Coprime W:=hW.of_dvd_left hPN
  have hLedger:(p*Z)*G p (e+1+1)=W*p^1*G p (e+1):=by
    rw [show e+1+1=e+2 by omega,pow_one]
    unfold W
    conv_lhs => rw [←hU]
    ring
  have hStep:RevisitCanonicalWalk.Walk B (p*n) (m*p^1) W (k+1):=
    RevisitCanonicalWalk.Walk.step (RevisitStructural.scale h p) hp (by decide) hR hC hm
      (by simp) hLedger (fun _=>one_dvd _)
  exact ⟨W,by simpa using hStep,hPW.mul_left hW⟩

#print axioms one_defect
#print axioms unit_extend
end RevisitInduction
