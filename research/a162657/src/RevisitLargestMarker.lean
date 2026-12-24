import RevisitPowerMarker
namespace RevisitLargestMarker
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 10000000

/-- A prime larger than every prime factor of B is absent
from both B and its totient, hence from the standard
geometric-return period B*phi(B). -/
theorem avoids_totient {t B:ℕ} (ht:t.Prime) (hB:0<B)
    (hS:∀r∈B.primeFactors,r<t):
    ¬t∣B*B.totient:=by
  have hNB:¬t∣B:=by
    intro hD
    exact (lt_irrefl t) (hS t (Nat.mem_primeFactors.mpr ⟨ht,hD,hB.ne'⟩))
  have hProd:t.Coprime (∏r∈B.primeFactors,(r-1)):=by
    apply Nat.Coprime.prod_right
    intro r hr
    have hR:0<r-1:=by have hh:=(Nat.mem_primeFactors.mp hr).1.two_le;omega
    exact (ht.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hR (by have hh:=hS r hr;omega))
  have hNT:¬t∣B.totient:=by
    intro hh
    have hD:t∣B.totient*(∏r∈B.primeFactors,r):=dvd_mul_of_dvd_left hh _
    rw [Nat.totient_mul_prod_primeFactors] at hD
    exact ((ht.coprime_iff_not_dvd).mp hProd) ((ht.dvd_mul.mp hD).resolve_left hNB)
  exact fun hh=>(ht.dvd_mul.mp hh).elim hNB hNT

/-- If the largest used prime is the cleared target t, and an
old row's unpaid remainder has only smaller prime factors,
neither its lock nor its length can contain t. -/
theorem largest_marker_lock {n M W p t u L g:ℕ} (hn:0<n) (h:Reach n M W)
    (ht:t.Prime) (ht2:t≠2) (hu:u.Prime) (hT:v t W=0)
    (hL:0<L) (hg:0<g) (hgL:g∣L)
    (hGate:∀j:ℕ,G u L∣W*G u j↔g∣j)
    (hLargest:∀ r : ℕ, r.Prime → r∣M → r≤t)
    (hSmall:∀r∈(G u L/Nat.gcd (G u L) W).primeFactors,r<t)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    ¬t∣L:=by
  let A:=G u L
  let B:=A/Nat.gcd A W
  have hA:0<A:=Gpos _ _ hL
  have hBD:B∣A:=Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hB:0<B:=Nat.pos_of_dvd_of_pos hBD hA
  have hC:u.Coprime B:=by
    have hh:(G u L).Coprime (u^1):=RankThreeSaturationHigh.geom_coprime_pow hu hL
    exact (by simpa using hh.symm : u.Coprime A).of_dvd_right hBD
  have hD:B∣G u (B.totient*B):=geom_return hC
  have hGateB:∀j:ℕ,B∣G u j↔g∣j:=fun j=>(RevisitLockRemainder.reduce_lock hA).symm.trans (hGate j)
  have hG:g∣B.totient*B:=(hGateB _).mp hD
  have hNo:¬t∣B.totient*B:=by rw [mul_comm];exact avoids_totient ht hB hSmall
  have hNot:¬t∣g:=fun hh=>hNo (hh.trans hG)
  intro hD
  obtain ⟨r,hr,hLt,hW,hM⟩:=RevisitPrimeMarker.max_marker hn h ht ht2 hu hT hD hNot hGate hMax
  exact (not_le_of_gt hLt) (hLargest r hr hM)

/-- In particular, at a maximum one-defect core where the
cleared target is the largest prime of the witness, its own
row length is not divisible by itself. -/
theorem largest_cleared_own_row {n M W p t L R g:ℕ} (hn:0<n) (h:Reach n M W)
    (ht:t.Prime) (ht2:t≠2) (hT:v t W=0) (hL:0<L) (hg:0<g) (hgL:g∣L)
    (hR:0<R) (hC:t.Coprime R) (hm:M=t^(L-1)*R)
    (hGate:∀j:ℕ,G t L∣W*G t j↔g∣j)
    (hLargest:∀ r : ℕ, r.Prime → r∣M → r≤t)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    ¬t∣L:=by
  have hBD:=RevisitLockRemainder.lock_divides_other_row ht hL hR hC hm (invariant hn h).2.2.1
  have hSmall:∀r∈(G t L/Nat.gcd (G t L) W).primeFactors,r<t:=by
    intro r hr
    obtain ⟨hrP,hrD,_⟩:=Nat.mem_primeFactors.mp hr
    have hrR:r∣R:=hrD.trans hBD
    have hrM:r∣M:=by rw [hm];exact hrR.trans (dvd_mul_left _ _)
    have hLe:=hLargest r hrP hrM
    have hNe:r≠t:=by
      intro he
      subst r
      exact ((ht.coprime_iff_not_dvd).mp hC) hrR
    omega
  exact largest_marker_lock hn h ht ht2 ht hT hL hg hgL hGate hLargest hSmall hMax

#print axioms avoids_totient
#print axioms largest_marker_lock
#print axioms largest_cleared_own_row
end RevisitLargestMarker
