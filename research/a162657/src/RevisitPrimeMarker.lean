import RevisitPairMinimum
import QuantitativeSourceTower
namespace RevisitPrimeMarker
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 10000000

/-- For prime length t, a prime divisor r distinct from t of
G_u(t) has multiplicative return exactly t, hence r≡1 mod t.
Elementary Fermat proof; no primitive-divisor existence
assumption. -/
theorem prime_layer {u t r:ℕ} (hu:u.Prime) (ht:t.Prime) (hr:r.Prime)
    (hne:r≠t) (hD:r∣G u t):
    t∣r-1:=by
  have hru:r≠u:=by
    intro he
    subst r
    exact own_not_dvd hu.one_lt ht.pos hD
  obtain ⟨d,hd,hGate⟩:=OneCarrierWindow.exact_gate hu hr hru.symm
  have hdt:d∣t:=(hGate _).mp hD
  have he:d=t:=by
    rcases (Nat.dvd_prime ht).mp hdt with h|h
    · omega
    · exact h
  have hNo:¬r∣u-1:=by
    intro h
    have hMod:u%r=1:=by
      have hh:=Nat.mod_eq_zero_of_dvd h
      have hu1:1≤u:=hu.one_lt.le
      have hEq:u=(u-1)+1:=by omega
      rw [hEq,Nat.add_mod,hh,zero_add,Nat.mod_eq_of_lt (by have hh:=hr.two_le;omega:1<r),Nat.mod_eq_of_lt (by have hh:=hr.two_le;omega:1<r)]
    have hh:=Nat.mod_eq_zero_of_dvd hD
    rw [G_mod_one (by have h:=hr.two_le;omega) hMod] at hh
    have hRT:r∣t:=Nat.dvd_of_mod_eq_zero hh
    exact hne ((Nat.prime_dvd_prime_iff_eq hr ht).mp hRT)
  have hrU:¬r∣u:=fun h=>hru ((Nat.prime_dvd_prime_iff_eq hr hu).mp h)
  have hF:=natural_fermat hr hu.pos hrU
  have hEq:=G_sub_one u (r-1) hu.one_lt.le
  have hMul:r∣(u-1)*G u (r-1):=by rw [hEq];exact hF
  have hG: r∣G u (r-1):=(hr.dvd_mul.mp hMul).resolve_left hNo
  have hDr:d∣r-1:=(hGate _).mp hG
  rwa [he] at hDr

/-- If a prime marker t divides a paid row length but not its
lock, the entire marker layer is unspent in residual stock:
strong divisibility prevents its overlap with the lock. -/
theorem marker_in_stock {u t L Z g:ℕ} (hu:u.Prime) (ht:t.Prime)
    (htL:t∣L) (htg:¬t∣g)
    (hGate:∀j:ℕ,G u L∣Z*G u j↔g∣j):
    G u t∣Z:=by
  have hD:G u t∣G u L:=by
    obtain ⟨k,hk⟩:=htL
    rw [hk]
    exact period_funding (dvd_refl _)
  have hLock:G u L∣Z*G u g:=(hGate g).mpr (dvd_refl _)
  have hC:(G u t).Coprime (G u g):=by
    unfold Nat.Coprime
    rw [RevisitDivisorMove.geom_gcd hu.two_le]
    have hh:t.Coprime g:=(ht.coprime_iff_not_dvd).mpr htg
    rw [hh.gcd_eq_one]
    simp [G]
  exact hC.dvd_of_dvd_mul_right (hD.trans hLock)

/-- At a maximum-stock one-defect state, the unspent prime
marker layer for the cleared target t forces a USED prime
strictly larger than t. Every such marker divisor in stock
is congruent to 1 mod t, whereas fresh primes are −1 mod t. -/
theorem max_marker {n M W p t u L g:ℕ} (hn:0<n) (h:Reach n M W)
    (ht:t.Prime) (ht2:t≠2) (hu:u.Prime) (hT:v t W=0)
    (htL:t∣L) (htg:¬t∣g)
    (hGate:∀j:ℕ,G u L∣W*G u j↔g∣j)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    ∃r:ℕ,r.Prime∧t<r∧r∣W∧r∣M:=by
  have hStock:=marker_in_stock hu ht htL htg hGate
  have hG:1<G u t:=by
    have htPos:0<t-1:=by have h:=ht.two_le;omega
    have he:t=t-1+1:=by omega
    rw [he,Gsucc]
    have h1:0<G u (t-1):=Gpos _ _ htPos
    have h2:0<u^(t-1):=pow_pos hu.pos _
    omega
  obtain ⟨r,hr,hR⟩:=Nat.exists_prime_and_dvd (by omega:G u t≠1)
  have hrW:r∣W:=hR.trans hStock
  have hW:0<W:=(invariant hn h).2.1
  have hrt:r≠t:=by
    intro he
    subst r
    have hh:=ht.factorization_pos_of_dvd hW.ne' hrW
    change 0<v t W at hh
    omega
  have hPrev:t∣r-1:=prime_layer hu ht hr hrt hR
  have hLt:t<r:=by have hh:=Nat.le_of_dvd (by have hh:=hr.two_le;omega:0<r-1) hPrev;omega
  refine ⟨r,hr,hLt,hrW,?_⟩
  by_contra! hFresh
  obtain ⟨_,_,_,hNext⟩:=RevisitFreshBarrier.fresh_barrier hn h ht hr hT hFresh hrW hMax
  have hTwo:=Nat.dvd_sub hNext hPrev
  have he:r+1-(r-1)=2:=by have hh:=hr.two_le;omega
  rw [he] at hTwo
  exact ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp hTwo)

#print axioms prime_layer
#print axioms marker_in_stock
#print axioms max_marker
end RevisitPrimeMarker
