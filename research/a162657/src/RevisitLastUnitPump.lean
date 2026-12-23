import RevisitInduction
namespace RevisitLastUnitPump
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000

/-- A single accepting unit update on a target prime provides a
whole independent exponent tower. Scaling the initial stock and
changing ONLY the final increment from 1 to k+1 preserves the
ledger; the sole remaining requirement is the new row's quietness.
This converts a paid-path certificate into an infinite family. -/
theorem tower {n m Z t p e R:ℕ} (hn:0<n) (hp:p.Prime) (hPN:p∣n)
    (h:RevisitCanonicalWalk.Walk false n m Z t)
    (hR:0<R) (hC:p.Coprime R) (hm:m=p^e*R)
    (hPay:p*G p (e+1)∣Z)
    (hAccept:n.Coprime ((Z/(p*G p (e+1)))*G p (e+2))):
    ∀k:ℕ,n.Coprime (G p (e+k+2))→
      ∃W:ℕ,RevisitCanonicalWalk.Walk false (p^k*n) (m*p^(k+1)) W (t+1)∧
          (p^k*n).Coprime W:=by
  intro k hQuiet
  let U:=Z/(p*G p (e+1))
  let W:=U*G p (e+k+2)
  have hU:U*(p*G p (e+1))=Z:=Nat.div_mul_cancel hPay
  have hNu:n.Coprime U:=hAccept.of_dvd_right (dvd_mul_right _ _)
  have hNW:n.Coprime W:=hNu.mul_right hQuiet
  have hPW:p.Coprime W:=hNW.of_dvd_left hPN
  have hAll:(p^k*n).Coprime W:=(hPW.pow_left _).mul_left hNW
  have hPay':p^(k+1)∣p^k*Z:=by
    refine ⟨U*G p (e+1),?_⟩
    rw [←hU,pow_succ]
    ring
  have hEq:(p^k*Z)*G p (e+(k+1)+1)=W*p^(k+1)*G p (e+1):=by
    rw [show e+(k+1)+1=e+k+2 by omega,←hU,pow_succ]
    unfold W
    ring
  have hStep:RevisitCanonicalWalk.Walk false (p^k*n) (m*p^(k+1)) W (t+1):=
    RevisitCanonicalWalk.Walk.step (RevisitStructural.scale h (p^k)) hp (by omega) hR hC hm hPay' hEq (by simp)
  exact ⟨W,hStep,hAll⟩

theorem tower_attained {n m Z t p e R:ℕ} (hn:0<n) (hp:p.Prime) (hPN:p∣n)
    (h:RevisitCanonicalWalk.Walk false n m Z t)
    (hR:0<R) (hC:p.Coprime R) (hm:m=p^e*R)
    (hPay:p*G p (e+1)∣Z)
    (hAccept:n.Coprime ((Z/(p*G p (e+1)))*G p (e+2))):
    ∀k:ℕ,n.Coprime (G p (e+k+2))→Den (m*p^(k+1))=p^k*n:=by
  intro k hQuiet
  obtain ⟨W,hW,hC⟩:=tower hn hp hPN h hR hC hm hPay hAccept k hQuiet
  have hPos:0<p^k*n:=Nat.mul_pos (pow_pos hp.pos _) hn
  exact RevisitPaidWalk.sound hPos (RevisitCanonicalWalk.to_paid hPos hW) hC

#print axioms tower
#print axioms tower_attained
end RevisitLastUnitPump
