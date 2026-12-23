import ShortPoweredMenu
namespace PrimitiveDescendantSeed
open Finset Polynomial Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open DescendantReserveDichotomy DescendantPoweredReserve UniformPoweredDescendantSteering ShortPoweredMenu
set_option maxHeartbeats 10000000

/-- A squarefree cyclotomic index containing a large marker prime
forces each prime divisor of that layer to be at least the marker:
either the divisor is the marker or its multiplicative order is
a multiple of it. -/
theorem marker_large {q d r ell:ℕ} (hq:q.Prime) (hr:r.Prime) (he:ell.Prime)
    (hrq:r≠q) (hd:1<d) (hSq:Squarefree d) (heD:ell∣d)
    (hCycl:r∣((cyclotomic d ℤ).eval (q:ℤ)).natAbs):ell≤r:=by
  let _ : Fact r.Prime:=⟨hr⟩
  have hNZ:(q:ZMod r)≠0:=fun h=>hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hOrderD:=ZMod.orderOf_dvd_card_sub_one hNZ
  have hOrderPos:0<orderOf (q:ZMod r):=by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h] at hOrderD
    have hh:=Nat.eq_zero_of_zero_dvd hOrderD
    have hr2:=hr.two_le
    omega
  rcases SquarefreeLayerStock.two_indices hd hSq hr hCycl with h|h
  · rw [h] at heD
    have hh:=Nat.le_of_dvd hOrderPos heD
    have hh':orderOf (q:ZMod r)≤r-1:=Nat.le_of_dvd (by have:=hr.two_le;omega) hOrderD
    omega
  · rw [h] at heD
    rcases he.dvd_mul.mp heD with heR|heO
    · exact Nat.le_of_dvd hr.pos heR
    · have hh:=Nat.le_of_dvd hOrderPos heO
      have hh':orderOf (q:ZMod r)≤r-1:=Nat.le_of_dvd (by have:=hr.two_le;omega) hOrderD
      omega

/-- The neutral-marker property does not require the marker to be
larger than the base or distinct from it. -/
theorem marker_quiet {q d r ell:ℕ} (hq:q.Prime) (hr:r.Prime) (he:ell.Prime)
    (hrq:r≠q) (hre:r≠ell) (he2:ell≠2) (hd:1<d) (hSq:Squarefree d) (heD:ell∣d)
    (hCycl:r∣((cyclotomic d ℤ).eval (q:ℤ)).natAbs):¬ell∣r+1:=by
  let _ : Fact r.Prime:=⟨hr⟩
  have hNZ:(q:ZMod r)≠0:=fun h=>hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hOrder:ell∣orderOf (q:ZMod r):=by
    rcases SquarefreeLayerStock.two_indices hd hSq hr hCycl with h|h
    · rwa [h] at heD
    · rw [h] at heD
      exact (he.dvd_mul.mp heD).resolve_left (fun hh=>hre ((Nat.prime_dvd_prime_iff_eq he hr).mp hh).symm)
  have hPrev:ell∣r-1:=hOrder.trans (ZMod.orderOf_dvd_card_sub_one hNZ)
  intro hNext
  have hTwo:=Nat.dvd_sub hNext hPrev
  have hR:=hr.two_le
  rw [show r+1-(r-1)=2 by omega] at hTwo
  exact he2 ((Nat.prime_dvd_prime_iff_eq he Nat.prime_two).mp hTwo)

/-- A source length divisible by a large squarefree index with both
target markers has a large, initially target-neutral funded seed.
No unproved primitive-prime distribution statement is needed. -/
theorem neutral_large_root {p q d L ell:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (he:ell.Prime) (hqell:q<ell)
    (hd:1<d) (hSq:Squarefree d) (_hOdd:Odd d) (heD:ell∣d) (hpD:p∣d) (hqD:q∣d) (hDL:d∣L):
    ∃r:ℕ,r.Prime∧ell≤r∧r∣G q L∧¬p∣r+1∧¬q∣r+1:=by
  obtain ⟨r,hr,hC,_hV⟩:=SquarefreeLayerResidue.low_root hq (by omega) hd hSq
  have hFund:r∣G q L:=hC.trans (SquarefreeLayerResidue.cyclo_funds hq.one_lt hd hDL)
  have hFundD:r∣G q d:=hC.trans (SquarefreeLayerResidue.cyclo_funds hq.one_lt hd (dvd_refl _))
  have hrq:r≠q:=fun h=>own_not_dvd hq.one_lt (by omega) (h ▸ hFundD)
  have hLarge:=marker_large hq hr he hrq hd hSq heD hC
  refine ⟨r,hr,hLarge,hFund,?_,?_⟩
  · exact marker_quiet hq hr hp hrq (by omega) (by omega) hd hSq hpD hC
  · exact marker_quiet hq hr hq hrq hrq (by omega) hd hSq hqD hC

/-- Every sufficiently large prime marker gives a precise dichotomy
on the corresponding source period. The high-target-charge case
may still be realizable, but it is no longer a shortage of initial
roots or unspent powered stock. -/
theorem marked_period_dichotomy {p q K d ell:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (he:ell.Prime) (hqell:q<ell)
    (heBig:stockBound p q K (shortBudget p q) (shortBudget p q)<ell)
    (hd:1<d) (hSq:Squarefree d) (hOdd:Odd d) (heD:ell∣d) (hpD:p∣d) (hqD:q∣d):
    (∃ c:ℕ,∀a b:ℕ,0<a→0<b→d∣b+c+1→∃m:ℕ,0<m∧Den m=p^a*q^b) ∨
      ∃ r H:ℕ,r.Prime∧ell≤r∧r∣G q d∧¬p∣r+1∧¬q∣r+1∧Rooted p q r H∧(p^K∣sig H∨q^K∣sig H):=by
  obtain ⟨r,hr,hrL,hrD,hrP,hrQ⟩:=neutral_large_root hp hq hpq hp3 he hqell hd hSq hOdd heD hpD hqD (dvd_refl _)
  rcases short_rooted_dichotomy (K:=K) hp hq hpq hp3 hr (by omega) (by omega) (by omega) hrD (by omega) with h|h
  · exact Or.inl h
  · obtain ⟨H,hRoot,hC⟩:=h
    exact Or.inr ⟨r,H,hr,hrL,hrD,hrP,hrQ,hRoot,hC⟩

#print axioms neutral_large_root
#print axioms marked_period_dichotomy
end PrimitiveDescendantSeed
