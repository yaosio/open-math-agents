import BinaryFunding
import PeriodicBank

namespace PowerBank
open Phase19 ChargeArithmetic PeriodicAdjoin BothParities ChargePeriods RankCarry PeriodicBank
open scoped BigOperators

theorem exact_geom_one {p r L : ℕ} (hp : p.Prime) (hr : r.Prime) (hL : 0<L)
    (h1 : r%p=1) (h4 : r%4=1) :
    v p (G r L)=v p L := by
  rcases hp.eq_two_or_odd with he|ho
  · subst p
    by_cases hE : Even L
    · obtain ⟨k,hk⟩ := even_iff_two_dvd.mp hE
      have hk0 : 0<k := by omega
      have hc : (2:ℕ).Coprime r := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
        have hh := Nat.mod_eq_zero_of_dvd h
        omega)
      have hSq : r^2%2=1 := by rw [Nat.pow_mod,h1]
      have hG2 : G r 2=r+1 := by simp [G,Finset.sum_range_succ,Nat.add_comm]
      have h2 : (r+1)%4=2 := by rw [Nat.add_mod,h4]
      have hDiv : 2^1∣r+1 := by
        apply Nat.dvd_of_mod_eq_zero
        change (r+1)%2=0
        omega
      have hno : ¬2^2∣r+1 := by
        intro h
        have hh := Nat.mod_eq_zero_of_dvd h
        omega
      have hV1 : 1≤v 2 (r+1) := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hDiv
      have hV2 : ¬2≤v 2 (r+1) := fun h =>
        hno ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
      have hV : v 2 (r+1)=1 := by omega
      rw [hk,exact_active_mul Nat.prime_two hr hc (by decide) (by decide) hSq hk0,
        hG2,hV,v_mul (by decide) hk0]
      change 1+v 2 k = (2:ℕ).factorization 2+v 2 k
      rw [Nat.prime_two.factorization_self]
    · have hNo : ¬2∣L := fun h => hE (even_iff_two_dvd.mpr h)
      have hGNo : ¬2∣G r L := by
        intro h
        have hh := Nat.mod_eq_zero_of_dvd h
        rw [G_mod_one (by decide) h1] at hh
        exact hNo (Nat.dvd_of_mod_eq_zero hh)
      rw [show v 2 (G r L)=0 from Nat.factorization_eq_zero_of_not_dvd hGNo,
        show v 2 L=0 from Nat.factorization_eq_zero_of_not_dvd hNo]
  · have hSub : p∣r-1 := (mod_one_iff_dvd_sub_one hp.one_lt hr.pos).mp h1
    have hNo : ¬p∣r := fun h => by
      have hh := Nat.mod_eq_zero_of_dvd h
      omega
    have H := lte_pow_sub_one hp (Nat.odd_iff.mpr ho) hr.one_lt hSub hNo hL.ne'
    rw [←G_sub_one _ _ hr.one_lt.le,
      Nat.factorization_mul (show r-1≠0 by have := hr.one_lt; omega) (Gpos _ _ hL).ne',
      Finsupp.add_apply] at H
    change v p (r-1)+v p (G r L)=v p (r-1)+v p L at H
    omega

theorem powBank_length {P : Finset ℕ} (hP : PrimeSet P) {r : ℕ} (hr : r.Prime)
    (h1 : ∀ p∈P, r%p=1) (h4 : r%4=1) (t : ℕ → ℕ) {p : ℕ} (hp : p∈P) :
    v p (G r (PowProd P t))=t p := by
  rw [exact_geom_one (hP p hp) hr (pow_prod_pos hP t) (h1 p hp) h4,
    powprod_v hP,if_pos hp]

theorem sigma_power_bank {P : Finset ℕ} (hP : PrimeSet P) {r : ℕ} (hr : r.Prime)
    (h1 : ∀ p∈P, r%p=1) (h4 : r%4=1) (t : ℕ → ℕ) :
    ∃ U : ℕ, (G r (PowProd P t))=PowProd P t*U ∧ U.Coprime (BaseProd P) := by
  obtain ⟨K,hK,hc⟩ := extract_prime_set hP (Gpos _ _ (pow_prod_pos hP t)).ne'
  have hE : (PowProd P (fun p => (G r (PowProd P t)).factorization p))=PowProd P t := by
    unfold PowProd
    apply Finset.prod_congr rfl
    intro p hp
    congr 1
    exact powBank_length hP hr h1 h4 t hp
  rw [hE] at hK
  exact ⟨K,hK,hc⟩

#print axioms exact_geom_one
#print axioms sigma_power_bank
end PowerBank
