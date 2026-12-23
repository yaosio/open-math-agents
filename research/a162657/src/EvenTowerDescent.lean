import FullFreshPrimeTower
namespace EvenTowerDescent
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open DenominatorProjection
set_option maxHeartbeats 10000000

theorem Ddvd (m:ℕ):D m∣m:=Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m (Phase19.sig m))

/-- Adjoining an even prime-power row in the negative residue class
cannot hide an unattained smaller denominator. -/
theorem exact_descent {u q b n:ℕ} (hu:0<u) (hq:q.Prime) (hqU:q.Coprime u)
    (hb:Even b) (hMod:∀p,p.Prime→p∣u→q≡p-1 [MOD p])
    (hD:D (u*q^b)=n*q^b):D u=n:=by
  have hQuiet:u.Coprime (Phase19.sig (q^b)):=by
    apply Nat.coprime_of_dvd
    intro p hp hpu hps
    have hne:p≠q:=fun h=>hq.not_dvd_one (by have hd:=Nat.dvd_gcd (dvd_refl q) (h ▸ hpu); rwa [hqU.gcd_eq_one] at hd)
    exact hp.not_dvd_one (by have hd:=Nat.dvd_gcd (dvd_refl p) hps;rw [(FullFreshPrimeTower.quiet_even hp hq hne (hMod p hp hpu) hb).gcd_eq_one] at hd;exact hd)
  have hDQuiet: (D u).Coprime (Phase19.sig (q^b)):=hQuiet.coprime_dvd_left (Ddvd u)
  have hDQ:D (q^b)=q^b:=by rw [D,←den_gcd (pow_pos hq.pos _)];exact OneCarrierDonor.den_prime_pow hq b
  have hProj:=projection hu (pow_pos hq.pos _) (hqU.pow_left b).symm
  rw [hD,hDQuiet.gcd_eq_one,Nat.div_one,hDQ] at hProj
  let g:=(q^b).gcd (Phase19.sig u)
  have hgD:g∣q^b:=Nat.gcd_dvd_left _ _
  have hEq:D u=n*g:=by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos b)
    calc
      D u*q^b=D u*(q^b/g)*g:=by rw [mul_assoc,Nat.div_mul_cancel hgD]
      _=n*q^b*g:=by rw [←hProj]
      _=n*g*q^b:=by ring
  have hgd:g∣D u:=by rw [hEq];exact dvd_mul_left _ _
  have hC:(q^b).Coprime (D u):=(hqU.pow_left b).coprime_dvd_right (Ddvd u)
  have hg1:g=1:=by
    have hh:=Nat.dvd_gcd hgD hgd
    rw [hC.gcd_eq_one] at hh
    exact Nat.dvd_one.mp hh
  simpa [hg1] using hEq

/-- A bounded cofactor at a fresh prime-power tower rung is enough to
prove the base denominator. One can choose q=-1 modulo ALL primes up
to the asserted cofactor bound, so no knowledge of helper support is needed. -/
theorem bounded_descent {m n q b C:ℕ} (hm:0<m) (hq:q.Prime) (_hn:0<n)
    (hqC:C<q) (hb:Even b) (hMod:∀p,p.Prime→p≤C→q≡p-1 [MOD p])
    (hD:D m=n*q^b) (hSize:m≤q^b*C):∃u,0<u ∧ u≤C ∧ D u=n:=by
  have hdm:q^b∣m:=by have h:=Ddvd m;rw [hD] at h;exact (dvd_mul_left _ _).trans h
  obtain ⟨u,hu⟩:=hdm
  have hu0:0<u:=by by_contra h;rw [show u=0 by omega,mul_zero] at hu;omega
  have hU:u≤C:=Nat.le_of_mul_le_mul_left (by rwa [hu] at hSize) (pow_pos hq.pos _)
  have hqU:q.Coprime u:=hq.coprime_iff_not_dvd.mpr (fun hd=>by have hh:=Nat.le_of_dvd hu0 hd;omega)
  have hd:D (u*q^b)=n*q^b:=by rw [mul_comm,←hu,hD]
  exact ⟨u,hu0,hU,exact_descent hu0 hq hqU hb (fun p hp hd=>hMod p hp ((Nat.le_of_dvd hu0 hd).trans hU)) hd⟩
/-- Exact bounded feasibility equivalence for complete even towers.
For q sufficiently large with negative residues at every prime up to C,
a witness of size <= C*q^b exists iff the base denominator has a
witness <= C. The equivalence holds simultaneously for every even b. -/
theorem bounded_equiv {n q b C:ℕ} (hn:0<n) (hq:q.Prime) (hqC:C<q)
    (hb:Even b) (hMod:∀p,p.Prime→p≤C→q≡p-1 [MOD p])
    (hSig:∀u,0<u→u≤C→Phase19.sig u<q):
    (∃m,0<m ∧ m≤q^b*C ∧ D m=n*q^b) ↔ (∃u,0<u ∧ u≤C ∧ D u=n) :=by
  constructor
  · rintro ⟨m,hm,hM,hD⟩
    exact bounded_descent hm hq hn hqC hb hMod hD hM
  · rintro ⟨u,hu,hU,hD⟩
    have hqU:q.Coprime u:=hq.coprime_iff_not_dvd.mpr (fun hd=>by have hh:=Nat.le_of_dvd hu hd;omega)
    have hqSig:q.Coprime (Phase19.sig u):=hq.coprime_iff_not_dvd.mpr
      (fun hd=>not_lt_of_ge (Nat.le_of_dvd (sig_pos hu) hd) (hSig u hu hU))
    have hQuiet:u.Coprime (Phase19.sig (q^b)):=by
      apply Nat.coprime_of_dvd
      intro p hp hpu hps
      have hpC: p≤C := (Nat.le_of_dvd hu hpu).trans hU
      have hne:p≠q:=by omega
      have hc:=FullFreshPrimeTower.quiet_even hp hq hne (hMod p hp hpC) hb
      exact hp.not_dvd_one (by have hd:=Nat.dvd_gcd (dvd_refl p) hps;rw [hc.gcd_eq_one] at hd;exact hd)
    have hDQ:D (q^b)=q^b:=by rw [D,←den_gcd (pow_pos hq.pos _)];exact OneCarrierDonor.den_prime_pow hq b
    refine ⟨u*q^b,Nat.mul_pos hu (pow_pos hq.pos _),?_,?_⟩
    · rw [mul_comm];exact Nat.mul_le_mul_left _ hU
    · rw [projection hu (pow_pos hq.pos _) (hqU.pow_left b).symm,
        (hQuiet.coprime_dvd_left (Ddvd u)).gcd_eq_one,hDQ,(hqSig.pow_left b).gcd_eq_one,
        Nat.div_one,Nat.div_one,hD]
#print axioms bounded_equiv
#print axioms exact_descent
#print axioms bounded_descent
end EvenTowerDescent
