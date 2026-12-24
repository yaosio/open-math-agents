import RevisitRankNeutral
namespace RevisitClearedGate
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformPoweredDescendantSteering
set_option maxHeartbeats 12000000

/-- The lock already includes the full existing credit of every
cleared external prime. It is unnecessary to enlarge the lock
by a high-adic period for those primes. -/
theorem equal_credit_at_gate {p L Z g r:ℕ} (hL:0<L) (hZ:0<Z)
    (hg:0<g) (hgL:g∣L) (hGate:∀j:ℕ,G p L∣Z*G p j↔g∣j)
    (hClear:v r Z=0):
    v r (G p g)=v r (G p L):=by
  have hA:0<G p L:=Gpos _ _ hL
  have hB:0<G p g:=Gpos _ _ hg
  have hf:G p g∣G p L:=by
    obtain ⟨k,hk⟩:=hgL
    rw [hk]
    exact period_funding (dvd_refl _)
  have h1:v r (G p g)≤v r (G p L):=
    (Nat.factorization_le_iff_dvd hB.ne' hA.ne').mpr hf r
  have hLock:= (hGate g).mpr (dvd_refl _)
  have h2:v r (G p L)≤v r (Z*G p g):=
    (Nat.factorization_le_iff_dvd hA.ne' (Nat.mul_pos hZ hB).ne').mpr hLock r
  rw [v_mul hZ hB,hClear,zero_add] at h2
  omega

/-- For one cleared external prime, avoidance of one ordinary
prime factor of the multiplier suffices to preserve its credit.
The selected prime depends on row and gate, not the increment. -/
theorem multiplier_rule {p r L Z g:ℕ} (hp:p.Prime) (hr:r.Prime) (hne:p≠r)
    (hL:0<L) (hZ:0<Z) (hg:0<g) (hgL:g∣L)
    (hGate:∀j:ℕ,G p L∣Z*G p j↔g∣j) (hClear:v r Z=0):
    ∃ell:ℕ,ell.Prime∧∀j:ℕ,¬ell∣L/g+j→
      v r (G p (L+g*j))=v r (G p L):=by
  have hEq:=equal_credit_at_gate hL hZ hg hgL hGate hClear
  obtain ⟨d,hd,hReturn,hCarry⟩:=RevisitRankNeutral.exact_return hp hr hne
  have hd0:0<d:=by omega
  have hLg:g*(L/g)=L:=Nat.mul_div_cancel' hgL
  by_cases hActive:r∣G p L
  · have hPos:v r (G p L)>0:=hr.factorization_pos_of_dvd (Gpos _ _ hL).ne' hActive
    have hActiveg:r∣G p g:=by
      by_contra! h
      have hz:v r (G p g)=0:=Nat.factorization_eq_zero_of_not_dvd h
      omega
    have hdg:d∣g:=(hReturn _).mp hActiveg
    have hdL:d∣L:=(hReturn _).mp hActive
    have hvL:=hCarry L hL hdL
    have hvg:=hCarry g hg hdg
    have hv:v r (L/d)=v r (g/d):=by omega
    have hDiv:0<g/d:=Nat.div_pos (Nat.le_of_dvd hg hdg) hd0
    have hPow:r^(v r (g/d))∣g/d:=(hr.pow_dvd_iff_le_factorization hDiv.ne').mpr le_rfl
    have hA:d*r^(v r (L/d))∣g:=by
      rw [hv]
      have hh:=Nat.mul_dvd_mul_left d hPow
      rw [Nat.mul_div_cancel' hdg] at hh
      exact hh
    exact ⟨r,hr,fun j hAvoid=>RevisitRankNeutral.active_multiplier hr hd0 hL hg hgL hA hCarry hAvoid⟩
  · have hn:¬d∣L:=fun h=>hActive ((hReturn _).mpr h)
    let B:=d/Nat.gcd d g
    have hB:B≠1:=by
      intro he
      apply hn
      have hh:B∣L/g:=by rw [he];exact one_dvd _
      have hh':d∣g*(L/g):=(RevisitLockRemainder.reduce_lock hd0).mpr hh
      rwa [hLg] at hh'
    obtain ⟨ell,hEll,hEllD⟩:=Nat.exists_prime_and_dvd hB
    refine ⟨ell,hEll,?_⟩
    intro j hAvoid
    have hNew:¬r∣G p (L+g*j):=by
      intro hh
      have hD:d∣L+g*j:=(hReturn _).mp hh
      have hForm:L+g*j=g*(L/g+j):=by rw [mul_add,hLg]
      rw [hForm] at hD
      have hDiv:B∣L/g+j:=(RevisitLockRemainder.reduce_lock hd0).mp hD
      exact hAvoid (hEllD.trans hDiv)
    exact (Nat.factorization_eq_zero_of_not_dvd hNew).trans (Nat.factorization_eq_zero_of_not_dvd hActive).symm

/-- Stronger rank-only correction in a one-defect state: the
neutral increment is at most lock g times a constant depending
only on the number of cleared primes, NOT the row length. -/
theorem cleared_neutral {p L Z g:ℕ} (hp:p.Prime) (hL:0<L) (hZ:0<Z)
    (hg:0<g) (hgL:g∣L) (hGate:∀j:ℕ,G p L∣Z*G p j↔g∣j)
    (S:Finset ℕ) (hS:∀r∈S,r.Prime∧r≠p) (hClear:∀r∈S,v r Z=0):
    ∃δ:ℕ,0<δ∧g∣δ∧δ≤g*((S.card+1)*(S.card+1).factorial+1)∧
      (∀r∈S,v r (G p (L+δ))=v r (G p L)):=by
  classical
  have hEach:∀r:ℕ,∃ell:ℕ,r∈S→ell.Prime∧∀j:ℕ,¬ell∣L/g+j→
      v r (G p (L+g*j))=v r (G p L):=by
    intro r
    by_cases hr:r∈S
    · obtain ⟨ell,hP,hRule⟩:=multiplier_rule hp (hS r hr).1 (hS r hr).2.symm hL hZ hg hgL hGate (hClear r hr)
      exact ⟨ell,fun _=>⟨hP,hRule⟩⟩
    · exact ⟨1,fun h=>False.elim (hr h)⟩
  choose ell hEll using hEach
  let P:=S.image ell
  have hP:∀q∈P,q.Prime:=by
    intro q hq
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hq
    exact (hEll r hr).1
  have hCard:P.card≤S.card:=card_image_le
  obtain ⟨j,hj,hBound,hAvoid⟩:=RankCoprimeWindow.exists_offset P hP hCard (L/g)
  exact ⟨g*j,Nat.mul_pos hg hj,dvd_mul_right _ _,Nat.mul_le_mul_left _ hBound,
    fun r hr=>(hEll r hr).2 j (hAvoid _ (mem_image.mpr ⟨r,hr,rfl⟩))⟩

/-- With just one already cleared target, one of the first two
multiples of the exact lock always preserves it, even when its
old row valuation is positive or the protected prime is 2. -/
theorem cleared_pair_short {p r L Z g:ℕ} (hp:p.Prime) (hr:r.Prime)
    (hne:p≠r) (hL:0<L) (hZ:0<Z) (hg:0<g) (hgL:g∣L)
    (hGate:∀j:ℕ,G p L∣Z*G p j↔g∣j) (hClear:v r Z=0):
    ∃δ:ℕ,0<δ∧g∣δ∧δ≤2*g∧v r (G p (L+δ))=v r (G p L):=by
  obtain ⟨ell,hEll,hRule⟩:=multiplier_rule hp hr hne hL hZ hg hgL hGate hClear
  by_cases h:ell∣L/g+1
  · have hNo:¬ell∣L/g+2:=by
      intro h'
      have hh:=Nat.dvd_sub h' h
      have he:L/g+2-(L/g+1)=1:=by omega
      exact hEll.not_dvd_one (he ▸ hh)
    exact ⟨g*2,by omega,dvd_mul_right _ _,by rw [mul_comm],hRule 2 hNo⟩
  · exact ⟨g*1,by simpa using hg,dvd_mul_right _ _,by omega,hRule 1 h⟩

#print axioms equal_credit_at_gate
#print axioms multiplier_rule
#print axioms cleared_neutral
#print axioms cleared_pair_short
end RevisitClearedGate
