import RevisitPrimeMarker
namespace RevisitPowerMarker
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 12000000

/-- Prime layer order constraint for arbitrary integer base,
not just prime base. -/
theorem prime_layer_general {u t r:ℕ} (hu:1<u) (ht:t.Prime) (hr:r.Prime)
    (hne:r≠t) (hD:r∣G u t):
    t∣r-1:=by
  have hru:¬r∣u:=by
    intro h
    have hForm:G u t=1+u*G u (t-1):=by
      have he:1+(t-1)=t:=by have hh:=ht.pos;omega
      rw [←he,Gadd]
      simp [G]
    have hDiv:r∣u*G u (t-1):=dvd_mul_of_dvd_left h _
    have hh:=Nat.dvd_sub hD hDiv
    rw [hForm,show 1+u*G u (t-1)-u*G u (t-1)=1 by omega] at hh
    exact hr.not_dvd_one hh
  have hNo:¬r∣u-1:=by
    intro h
    have hh:=Nat.mod_eq_zero_of_dvd h
    have hEq:u=(u-1)+1:=by omega
    have hMod:u%r=1:=by rw [hEq,Nat.add_mod,hh,zero_add,Nat.mod_eq_of_lt (by have hh:=hr.two_le;omega:1<r),Nat.mod_eq_of_lt (by have hh:=hr.two_le;omega:1<r)]
    have hMod':=Nat.mod_eq_zero_of_dvd hD
    rw [G_mod_one (by have hh:=hr.two_le;omega) hMod] at hMod'
    exact hne ((Nat.prime_dvd_prime_iff_eq hr ht).mp (Nat.dvd_of_mod_eq_zero hMod'))
  have hF:=natural_fermat hr (by omega:0<u) hru
  have hEq:=G_sub_one u (r-1) hu.le
  have hMul:r∣(u-1)*G u (r-1):=by rw [hEq];exact hF
  have hG:r∣G u (r-1):=(hr.dvd_mul.mp hMul).resolve_left hNo
  have hBoth:r∣Nat.gcd (G u t) (G u (r-1)):=Nat.dvd_gcd hD hG
  rw [RevisitDivisorMove.geom_gcd (by omega:2≤u)] at hBoth
  have hGcdD:Nat.gcd t (r-1)∣t:=Nat.gcd_dvd_left _ _
  rcases (Nat.dvd_prime ht).mp hGcdD with h|h
  · rw [h] at hBoth
    simp [G,hr.ne_one] at hBoth
  · exact h ▸ Nat.gcd_dvd_right t (r-1)

/-- If the t-primary length exceeds that of its lock, the
first omitted t-power cyclotomic layer is fully residual.
Proof uses strong divisibility and divides out the lower
layer already in the gcd. -/
theorem omitted_layer {u t L Z g:ℕ} (hu:1<u) (ht:t.Prime) (hL:0<L) (hg:0<g)
    (hGt:v t g<v t L)
    (hGate:∀j:ℕ,G u L∣Z*G u j↔g∣j):
    G (u^(t^(v t g))) t∣Z:=by
  let k:=v t g
  let d:=t^(k+1)
  let B:=G u (t^k)
  let A:=G u d
  let C:=G (u^(t^k)) t
  have hd:0<d:=pow_pos ht.pos _
  have hDL:d∣L:=(ht.pow_dvd_iff_le_factorization hL.ne').mpr (show k+1≤v t L by omega)
  have hAL:A∣G u L:=by obtain ⟨j,hj⟩:=hDL;rw [hj];exact period_funding (dvd_refl _)
  have hLock:G u L∣Z*G u g:=(hGate g).mpr (dvd_refl _)
  have hPaid:A∣Z*G u g:=hAL.trans hLock
  have hA:0<A:=Gpos _ _ hd
  have hG0:Nat.gcd d g∣t^k:=by
    have hD:Nat.gcd d g∣d:=Nat.gcd_dvd_left _ _
    obtain ⟨j,hj,hJ⟩:=(Nat.dvd_prime_pow ht).mp hD
    have hJG:t^j∣g:=hJ ▸ Nat.gcd_dvd_right d g
    have hLe:j≤k:=(ht.pow_dvd_iff_le_factorization hg.ne').mp hJG
    rw [hJ]
    exact pow_dvd_pow _ hLe
  have hG:Nat.gcd A (G u g)∣B:=by
    unfold A B
    rw [RevisitDivisorMove.geom_gcd (by omega:2≤u)]
    obtain ⟨j,hj⟩:=hG0
    rw [hj]
    exact period_funding (dvd_refl _)
  have hForm:A=B*C:=by
    unfold A B C d
    rw [pow_succ,G_times]
  let D:=Nat.gcd A (G u g)
  have hD:0<D:=Nat.gcd_pos_of_pos_left _ hA
  have hReduced:A/D∣Z:=by
    have hh:A∣G u g*Z:=by simpa [mul_comm] using hPaid
    exact (RevisitLockRemainder.reduce_lock hA).mp hh
  obtain ⟨w,hw⟩:=show D∣B from hG
  have hRatio:A/D=w*C:=by
    rw [hForm,hw,mul_assoc,Nat.mul_div_cancel_left _ hD]
  rw [hRatio] at hReduced
  exact (dvd_mul_left _ _).trans hReduced

/-- Any omitted power of the cleared target in a row's gate
forces a larger already-used residual prime; all fresh
residual primes have the opposite congruence. -/
theorem max_power_marker {n M W p t u L g:ℕ} (hn:0<n) (h:Reach n M W)
    (ht:t.Prime) (ht2:t≠2) (hu:u.Prime) (hT:v t W=0)
    (hL:0<L) (hg:0<g) (hGt:v t g<v t L)
    (hGate:∀j:ℕ,G u L∣W*G u j↔g∣j)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    ∃r:ℕ,r.Prime∧t<r∧r∣W∧r∣M:=by
  let v0:=u^(t^(v t g))
  have hv:1<v0:=one_lt_pow₀ hu.one_lt (pow_pos ht.pos _).ne'
  have hStock:G v0 t∣W:=omitted_layer hu.one_lt ht hL hg hGt hGate
  have hG:1<G v0 t:=by
    have hPos:0<t-1:=by have hh:=ht.two_le;omega
    have he:t=t-1+1:=by omega
    rw [he,Gsucc]
    have hh:=Gpos v0 (t-1) hPos
    have hh':0<v0^(t-1):=pow_pos (by omega) _
    omega
  obtain ⟨r,hr,hDiv⟩:=Nat.exists_prime_and_dvd (by omega:G v0 t≠1)
  have hrW:=hDiv.trans hStock
  have hW:0<W:=(invariant hn h).2.1
  have hrt:r≠t:=by
    intro he
    subst r
    have hh:=ht.factorization_pos_of_dvd hW.ne' hrW
    change 0<v t W at hh
    omega
  have hPrev:t∣r-1:=prime_layer_general hv ht hr hrt hDiv
  have hLt:t<r:=by have hh:=Nat.le_of_dvd (by have hh:=hr.two_le;omega:0<r-1) hPrev;omega
  refine ⟨r,hr,hLt,hrW,?_⟩
  by_contra! hFresh
  obtain ⟨_,_,_,hNext⟩:=RevisitFreshBarrier.fresh_barrier hn h ht hr hT hFresh hrW hMax
  have hTwo:=Nat.dvd_sub hNext hPrev
  rw [show r+1-(r-1)=2 by have hh:=hr.two_le;omega] at hTwo
  exact ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp hTwo)

#print axioms prime_layer_general
#print axioms omitted_layer
#print axioms max_power_marker
end RevisitPowerMarker
