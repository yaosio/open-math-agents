import PriorityCarry
import Triple3731

namespace ShortBank
open Phase19 ChargeArithmetic GatedCarry RankCarry Triple3731
open scoped BigOperators

theorem separated {d A k : ℕ} (hk : 0<k) (hkd : k<d) (hA : d∣A) : ¬d∣A+k := by
  intro h
  have hh := Nat.dvd_sub h hA
  rw [Nat.add_sub_cancel_left] at hh
  exact (not_le_of_gt hkd) (Nat.le_of_dvd hk hh)

theorem avoid_two_in_three {d e A : ℕ} (hd : 3≤d) (he : 3≤e) :
    ∃ t≤2, ¬d∣A+t ∧ ¬e∣A+t := by
  by_cases h0 : d∣A
  · have h1 := separated (d:=d) (A:=A) (k:=1) (by decide) (by omega) h0
    have h2 := separated (d:=d) (A:=A) (k:=2) (by decide) (by omega) h0
    by_cases he1 : e∣A+1
    · exact ⟨2,by decide,h2,by
        have h := separated (d:=e) (A:=A+1) (k:=1) (by decide) (by omega) he1
        simpa [Nat.add_assoc] using h⟩
    · exact ⟨1,by decide,h1,he1⟩
  · by_cases he0 : e∣A
    · have he1 := separated (d:=e) (A:=A) (k:=1) (by decide) (by omega) he0
      have he2 := separated (d:=e) (A:=A) (k:=2) (by decide) (by omega) he0
      by_cases hd1 : d∣A+1
      · exact ⟨2,by decide,by
          have h := separated (d:=d) (A:=A+1) (k:=1) (by decide) (by omega) hd1
          simpa [Nat.add_assoc] using h,he2⟩
      · exact ⟨1,by decide,hd1,he1⟩
    · exact ⟨0,by decide,by simpa using h0,by simpa using he0⟩

theorem order_for_new_prime_ge_three {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlarge : p+1<q) :
    3≤orderOf (p:ZMod (q^1)) := by
  have hbound := order_gt_capacity hp hq (show p<q by omega) (by decide : 0<1)
  by_contra! hc
  have he : orderOf (p:ZMod (q^1))=2 := by omega
  have hg : q^1∣G p 2 := (G_div_iff_power_order hp hq (show p<q by omega)).mpr
    (by rw [he])
  have hG : G p 2=p+1 := by simp [G,Finset.sum_range_succ,Nat.add_comm]
  rw [pow_one,hG] at hg
  exact (not_le_of_gt hlarge) (Nat.le_of_dvd (by omega) hg)

/-- Independent 0,1,2 charges are enough for an arbitrary old prime
set whose quiet tests have a single common modulus at each row.
No common modulus is required to include the new prime's gate. -/
theorem adjoining_short_bank {P : Finset ℕ} {q b : ℕ}
    (hP : PrimeSet P) (hq : q.Prime) (hLarge : ∀ p∈P, p+1<q)
    (g : ℕ → ℕ) (hg : ∀ p∈P, 3≤g p)
    (hQuiet : ∀ p∈P, ∀ L, ¬g p∣L → QuietAt P p L)
    (hBank : ∀ t : ℕ→ℕ, (∀ p∈P, t p≤2) →
      Nonempty (Payment (insert q P) q (b+1) t))
    (a : ℕ→ℕ) (ha : a q=b) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=q^b*PowProd P a := by
  classical
  have hqP : q∉P := fun h => by have := hLarge q h; omega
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
  have hc (p : ℕ) (hp : p∈P) : ∃ t≤2, ¬g p∣L p+t ∧ ¬d p∣L p+t :=
    avoid_two_in_three (hg p hp) (order_for_new_prime_ge_three (hP p hp) hq (hLarge p hp))
  let t : ℕ→ℕ := fun p => if h : p∈P then Classical.choose (hc p h) else 0
  have ht (p : ℕ) (hp : p∈P) :
      t p≤2 ∧ ¬g p∣L p+t p ∧ ¬d p∣L p+t p := by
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
    have hOld := hQuiet p hp _ (ht p hp).2.1
    have hNew : ¬q∣G p (L p+t p) := by
      intro h
      have hd : q^1∣G p (L p+t p) := by simpa using h
      exact (ht p hp).2.2 ((G_div_iff_power_order (k:=1) (hP p hp) hq
        (show p<q by have := hLarge p hp; omega)).mp hd)
    exact (hq.coprime_iff_not_dvd.mpr hNew).symm.mul_right hOld
  obtain ⟨m,hm,he⟩ := anchored hPt (Finset.mem_insert_self q P) hH hAct
  refine ⟨m,hm,?_⟩
  rw [he]
  unfold PowProd
  rw [Finset.prod_insert hqP,ha]

#print axioms adjoining_short_bank
end ShortBank
