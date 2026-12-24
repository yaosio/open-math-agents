import RevisitExchange
namespace RevisitProtectedValve
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformPoweredDescendantSteering
set_option maxHeartbeats 9000000

/-- A paid divisor-successor rewrite preserves any reserved factor A
coprime to the consumed divisor D, even if the reserve is only
needed in an auxiliary product with X. -/
theorem preserve {A X D Z:ℕ} (hD:0<D) (hPay:D∣Z)
    (hC:A.Coprime D) (hNeed:A∣Z*X):
    A∣(Z+Z/D)*X:=by
  obtain ⟨k,hk⟩:=hPay
  have hDiv:Z/D=k:=by rw [hk,Nat.mul_div_cancel_left _ hD]
  have hOld:A∣D*(k*X):=by
    have he:Z*X=D*(k*X):=by rw [hk];ring
    rwa [←he]
  have hKeep:A∣k*X:=hC.dvd_of_dvd_mul_left hOld
  have hEq:(Z+Z/D)*X=(k*X)*(D+1):=by rw [hDiv,hk];ring
  rw [hEq]
  exact dvd_mul_of_dvd_left hKeep _

/-- In particular a fresh prime can be reserved intact when the
consumed stock is coprime to it. -/
theorem reserve_prime {r D Z:ℕ} (hr:r.Prime) (hD:0<D) (hPay:D∣Z)
    (hNo:¬r∣D) (hR:r∣Z):r∣Z+Z/D:=by
  simpa using preserve (X:=1) hD hPay ((hr.coprime_iff_not_dvd).mpr hNo) (by simpa using hR)

/-- If an auxiliary move consumes no factor of the old geometric
row, it cannot increase that row's locked period. -/
theorem keep_gate {p L D Z g h:ℕ} (hD:0<D) (hPay:D∣Z)
    (hC:(G p L).Coprime D)
    (hOld:∀k:ℕ,G p L∣Z*G p k↔g∣k)
    (hNew:∀k:ℕ,G p L∣(Z+Z/D)*G p k↔h∣k):
    h∣g:=by
  exact (hNew g).mp (preserve hD hPay hC ((hOld g).mpr (dvd_refl _)))

/-- A precise unlock lemma for a blocked target. A paid auxiliary
rewrite D→D+1 that consumes neither p nor any factor in its old
geometric row preserves the old lock period g and adds the exact
p-credit of D+1. If this makes g affordable, p can legally move.
This is a sufficient exchange condition, not a global escape theorem. -/
theorem unlock {p L D Z g:ℕ} (hp:p.Prime) (hL:0<L) (hD:0<D) (hZ:0<Z)
    (hPay:D∣Z) (hNo:¬p∣D) (hC:(G p L).Coprime D)
    (hg:0<g) (hgL:g∣L) (hGate:∀k:ℕ,G p L∣Z*G p k↔g∣k)
    (hCredit:g≤v p Z+v p (D+1)):
    let W:=Z+Z/D
    v p W=v p Z+v p (D+1) ∧
      p^g*(G p L/G p g)∣W:=by
  let W:=Z+Z/D
  obtain ⟨k,hk⟩:=hPay
  have hk0:0<k:=by by_contra! h;rw [show k=0 by omega,mul_zero] at hk;omega
  have hDiv:Z/D=k:=by rw [hk,Nat.mul_div_cancel_left _ hD]
  have hW:W=k*(D+1):=by unfold W;rw [hDiv,hk];ring
  have hVD:v p D=0:=Nat.factorization_eq_zero_of_not_dvd hNo
  have hVZ:v p Z=v p k:=by rw [hk,v_mul hD hk0,hVD,zero_add]
  have hVW:v p W=v p Z+v p (D+1):=by rw [hW,v_mul hk0 (by omega),hVZ]
  refine ⟨hVW,?_⟩
  have hW0:0<W:=by rw [hW];positivity
  have hPayP:p^g∣W:=(hp.pow_dvd_iff_le_factorization hW0.ne').mpr (by change g≤v p W;rw [hVW];exact hCredit)
  have hOld:G p L∣W*G p g:=preserve hD ⟨k,hk⟩ hC ((hGate g).mpr (dvd_refl _))
  have hG:G p g∣G p (L+g):=by
    obtain ⟨j,hj⟩:=Nat.dvd_add hgL (dvd_refl g)
    rw [hj];exact period_funding (dvd_refl _)
  have hOld':G p L∣W*G p (L+g):=hOld.trans (Nat.mul_dvd_mul_left W hG)
  have hCop:(p^g).Coprime (G p L):=(RankThreeSaturationHigh.geom_coprime_pow hp hL).symm
  have hBoth:p^g*G p L∣W*G p (L+g):=hCop.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left hPayP _) hOld'
  exact (RevisitGeometricRewrite.rewrite_iff hp hg hgL).mp hBoth

#print axioms reserve_prime
#print axioms keep_gate
#print axioms unlock
end RevisitProtectedValve
