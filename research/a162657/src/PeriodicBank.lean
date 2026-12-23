import ShortBank

namespace PeriodicBank
open Phase19 ChargeArithmetic RankCarry
open scoped BigOperators

theorem choose_period_offset {g d L : ℕ} (hg : 1<g) (hd : 1<d) :
    ∃ t<2*g, (∃ k : ℕ, L+t=1+g*k) ∧ ¬d∣L+t := by
  let j := L%g
  let k := L/g
  have hj : j<g := Nat.mod_lt _ (by omega)
  have hL : j+g*k=L := Nat.mod_add_div L g
  have choice0 : ∃ t<g, ∃ m : ℕ, L+t=1+g*m := by
    by_cases h : j≤1
    · exact ⟨1-j,by omega,k,by omega⟩
    · exact ⟨g+1-j,by omega,k+1,by rw [Nat.mul_succ]; omega⟩
  obtain ⟨t,ht,m,hm⟩ := choice0
  by_cases hd0 : d∣L+t
  · refine ⟨t+g,by omega,⟨m+1,by rw [Nat.mul_succ]; omega⟩,?_⟩
    intro h
    have hdg : d∣g := by
      rw [←Nat.add_assoc] at h
      have he := Nat.dvd_sub h hd0
      rwa [Nat.add_sub_cancel_left] at he
    have hdgm : d∣g*m := dvd_mul_of_dvd_left hdg _
    rw [hm] at hd0
    have h1 := Nat.dvd_sub hd0 hdgm
    rw [Nat.add_sub_cancel] at h1
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hd) h1
  · exact ⟨t,by omega,⟨m,hm⟩,hd0⟩

def oldPeriod (P : Finset ℕ) (x : ℕ) : ℕ :=
    2*∏ p ∈ P.erase x,p*(p-1)

theorem oldPeriod_gt_one {P : Finset ℕ} (hP : PrimeSet P) (x : ℕ) :
    1<oldPeriod P x := by
  have h : 0<∏ p ∈ P.erase x,p*(p-1) := Finset.prod_pos (fun p hp =>
    Nat.mul_pos (hP p (Finset.mem_of_mem_erase hp)).pos
      (by have := (hP p (Finset.mem_of_mem_erase hp)).one_lt; omega))
  unfold oldPeriod
  omega

theorem oldPeriod_quiet {P : Finset ℕ} (hP : PrimeSet P) {x : ℕ} (hx : x∈P) (k : ℕ) :
    QuietAt P x (1+oldPeriod P x*k) := by
  apply quiet_of_no_other hP (by omega)
  intro p hp hpx hD
  have hprime := hP p hp
  have hc := (Nat.coprime_primes hprime (hP x hx)).mpr hpx
  have hFermat := natural_fermat hprime (hP x hx).pos (hprime.coprime_iff_not_dvd.mp hc)
  have hm : x^(p-1)%p=1 :=
    (mod_one_iff_dvd_sub_one hprime.one_lt (pow_pos (hP x hx).pos _)).mpr hFermat
  have h1 : p∣G (x^(p-1)) p := by
    apply Nat.dvd_of_mod_eq_zero; rw [G_mod_one hprime.one_lt hm,Nat.mod_self]
  have h2 : p∣G x ((p-1)*p) := by
    rw [G_times]; exact dvd_mul_of_dvd_right h1 _
  have h3 : (p-1)*p∣oldPeriod P x := by
    unfold oldPeriod
    rw [mul_comm (p-1) p]
    exact dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun r => r*(r-1)) (Finset.mem_erase.mpr ⟨hpx,hp⟩)) _
  obtain ⟨j,hj⟩ := h3
  have h4 : p∣G x (oldPeriod P x*k) := by
    rw [hj,mul_assoc]
    exact period_funding h2
  rw [Gadd] at hD
  have hd : p∣G x 1 := by
    have hh := Nat.dvd_sub hD (dvd_mul_of_dvd_right h4 (x^1))
    rw [Nat.add_sub_cancel] at hh
    exact hh
  exact hprime.not_dvd_one (by simpa [G] using hd)

/-- Arbitrary old prime set: a bank with bounded per-prime slots
makes every old row avoid both its old targets and the variable q. -/
theorem adjoining_period_bank {P : Finset ℕ} {q b : ℕ}
    (hP : PrimeSet P) (hq : q.Prime) (hLarge : ∀ p∈P, p<q)
    (hBank : ∀ t : ℕ→ℕ, (∀ p∈P, t p<2*oldPeriod P p) →
      Nonempty (Payment (insert q P) q (b+1) t))
    (a : ℕ→ℕ) (ha : a q=b) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=q^b*PowProd P a := by
  classical
  have hqP : q∉P := fun h => (lt_irrefl q) (hLarge q h)
  have hPt : PrimeSet (insert q P) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact hq
    · exact hP p h
  have hBase : BaseProd (insert q P)=q*BaseProd P := by
    exact Finset.prod_insert (f:=fun x => x) hqP
  have hErase : (insert q P).erase q=P := Finset.erase_insert hqP
  let L := fun p => a p+(G q (b+1)).factorization p+1
  let d := fun p => orderOf (p:ZMod (q^1))
  have hc (p : ℕ) (hp : p∈P) : ∃ t<2*oldPeriod P p,
      (∃ k, L p+t=1+oldPeriod P p*k) ∧ ¬d p∣L p+t :=
    choose_period_offset (oldPeriod_gt_one hP p) (order_gt_capacity (hP p hp) hq (hLarge p hp) (by decide))
  let t : ℕ→ℕ := fun p => if h : p∈P then Classical.choose (hc p h) else 0
  have ht (p : ℕ) (hp : p∈P) :
      t p<2*oldPeriod P p ∧ (∃ k, L p+t p=1+oldPeriod P p*k) ∧ ¬d p∣L p+t p := by
    simp only [t,dif_pos hp]
    exact Classical.choose_spec (hc p hp)
  obtain ⟨H⟩ := hBank t (fun p hp => (ht p hp).1)
  have hH : Payment (insert q P) q (a q+1) t := ha.symm ▸ H
  have hAct (p : ℕ) (hp : p∈(insert q P).erase q) :
      QuietAt (insert q P) p (a p+(G q (a q+1)).factorization p+t p+1) := by
    rw [hErase] at hp
    unfold QuietAt
    rw [hBase]
    have he : a p+(G q (a q+1)).factorization p+t p+1=L p+t p := by
      rw [ha]; unfold L; omega
    rw [he]
    obtain ⟨k,hk⟩ := (ht p hp).2.1
    have hOld : (G p (L p+t p)).Coprime (BaseProd P) := by
      rw [hk]
      exact oldPeriod_quiet hP hp k
    have hNew : ¬q∣G p (L p+t p) := by
      intro h
      have hd : q^1∣G p (L p+t p) := by simpa using h
      exact (ht p hp).2.2 ((G_div_iff_power_order (k:=1) (hP p hp) hq (hLarge p hp)).mp hd)
    exact (hq.coprime_iff_not_dvd.mpr hNew).symm.mul_right hOld
  obtain ⟨m,hm,he⟩ := anchored hPt (Finset.mem_insert_self q P) hH hAct
  refine ⟨m,hm,?_⟩
  rw [he]
  unfold PowProd
  rw [Finset.prod_insert hqP,ha]

#print axioms oldPeriod_quiet
#print axioms adjoining_period_bank
end PeriodicBank
