import RankCarry

namespace PriorityCarry
open Phase19 TripleCarry RankCarry
open scoped BigOperators

def Active (P : Finset ℕ) (p A : ℕ) : Prop :=
  ∃ q∈P, q≠p ∧ q∣G p A

theorem original_quiet {P : Finset ℕ} {p A : ℕ} (hP : PrimeSet P) (hA : 0<A)
    (h : ¬ Active P p A) : QuietAt P p A := by
  apply quiet_of_no_other hP hA
  intro q hq hne hd
  exact h ⟨q,hq,hne,hd⟩

theorem all_quiet_product {P : Finset ℕ} {a : ℕ → ℕ} (hP : PrimeSet P)
    (hQ : ∀ p∈P, QuietAt P p (a p+1)) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=PowProd P a := by
  have hm := pow_prod_pos hP a
  have h := (coprime_pow_prod_right (Nat.Coprime.prod_left hQ) a).symm
  refine ⟨PowProd P a,hm,?_⟩
  rw [sigma_product hP]
  exact den_of_coprime hm h

/-- On a finite target set, it is enough to provide two-choice funded
menus only in rows actually needed by the highest active source.
Higher rows start quiet, so if they receive no new charge they never
need a helper. No disjointness assumption is imposed on the auxiliary
prime factors across the *different alternatives* of a menu. -/
theorem priority_closed {P : Finset ℕ} (hP : PrimeSet P)
    (g : ℕ → ℕ)
    (hg : ∀ q∈P, 1<g q)
    (hQ : ∀ q∈P, ∀ L : ℕ, ¬g q∣L → QuietAt P q L)
    (hBank : ∀ s∈P, ∀ A : ℕ, 0<A → Active P s A → ∀ t : ℕ → ℕ,
      (∀ q∈P.erase s, t q≤1) →
      (∀ q∈P.erase s, s<q → ¬q∣G s A → t q=0) →
      Nonempty (Payment P s A t))
    (a : ℕ → ℕ) : ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=PowProd P a := by
  classical
  let U := P.filter (fun p => Active P p (a p+1))
  by_cases hU : U.Nonempty
  · let s := U.max' hU
    have hsU : s∈U := Finset.max'_mem U hU
    have hs : s∈P := (Finset.mem_filter.mp hsU).1
    have hA : Active P s (a s+1) := (Finset.mem_filter.mp hsU).2
    have hHigher (q : ℕ) (hq : q∈P) (hh : s<q) : ¬Active P q (a q+1) := by
      intro h
      have hqU : q∈U := Finset.mem_filter.mpr ⟨hq,h⟩
      exact (not_le_of_gt hh) (Finset.le_max' U q hqU)
    let F := G s (a s+1)
    let L := fun q => a q+F.factorization q+1
    let allow := fun q => q<s ∨ q∣F
    let t := fun q => if allow q then bit (g q) (L q) else 0
    have hbit (q : ℕ) : t q≤1 := by
      unfold t
      split
      · exact bit_le _ _
      · decide
    have hzero (q : ℕ) (hh : s<q) (hn : ¬q∣F) : t q=0 := by
      have ha : ¬allow q := fun h => h.elim (fun h => (not_lt_of_ge (Nat.le_of_lt hh)) h) hn
      simp only [t,ha,if_false]
    obtain ⟨H⟩ := hBank s hs (a s+1) (by omega) hA t
      (fun q _ => hbit q) (fun q _ hh hn => hzero q hh hn)
    apply anchored hP hs H
    intro q hq
    have hqP := Finset.mem_of_mem_erase hq
    by_cases ha : allow q
    · have hlen : a q+F.factorization q+t q+1=L q+bit (g q) (L q) := by
        have he : t q=bit (g q) (L q) := by simp only [t,ha,if_true]
        rw [he]; unfold L; omega
      change QuietAt P q (a q+F.factorization q+t q+1)
      rw [hlen]
      exact hQ q hqP _ (bit_quiet (hg q hqP))
    · have hqF : ¬q∣F := fun h => ha (Or.inr h)
      have hqs : ¬q<s := fun h => ha (Or.inl h)
      have hne := Finset.ne_of_mem_erase hq
      have hh : s<q := by omega
      have hv := Nat.factorization_eq_zero_of_not_dvd hqF
      change QuietAt P q (a q+F.factorization q+t q+1)
      rw [hv,hzero q hh hqF]
      simpa using original_quiet hP (show 0<a q+1 by omega) (hHigher q hqP hh)
  · apply all_quiet_product hP
    intro p hp
    apply original_quiet hP (show 0<a p+1 by omega)
    intro hpA
    exact hU ⟨p,Finset.mem_filter.mpr ⟨hp,hpA⟩⟩

#print axioms priority_closed
end PriorityCarry
