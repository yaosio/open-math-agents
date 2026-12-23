import FlexibleResidues

namespace ActivateSupport
open Phase19 RankCarry PeriodicAdjoin ChargePeriods DenominatorGrid BothParities
open scoped BigOperators

/-- Previously canceled helper primes can be made to appear in the
denominator without disturbing any other denominator prime. -/
theorem activate_rows {P S : Finset ℕ} (hP : PrimeSet P) (hS : S⊆P)
    (a : ℕ → ℕ) (B : ℕ) :
    ∃ w : ℕ, ∃ b : ℕ → ℕ, 0<w ∧
      (∀ p∈S, B<b p) ∧ Den w=Den (PowProd P a)*PowProd S b ∧
      (∀ p : ℕ, p.Prime → p∣w → p∈P) := by
  classical
  let m := PowProd P a
  let V : ℕ → ℕ := fun p => v p (sig m)
  let c : ℕ → ℕ := fun p => if p∈S then rowPeriod (insert 2 P) a p*(B+V p+1) else 0
  let b : ℕ → ℕ := fun p => a p+c p-V p-(a p-V p)
  let w := PowProd P (fun p => a p+c p)
  have hm : 0<m := pow_prod_pos hP _
  have hw : 0<w := pow_prod_pos hP _
  have hC (p : ℕ) (hp : p∈P) : rowPeriod (insert 2 P) a p∣c p := by
    by_cases h : p∈S
    · simp [c,h]
    · simp [c,h]
  have hV (p : ℕ) (hp : p∈P) : v p (sig w)=V p :=
    stable_sigma hP Nat.prime_two a c hC (Finset.mem_insert_of_mem hp)
  have hQ : PrimeSet (insert 2 P) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with he|he
    · exact he ▸ Nat.prime_two
    · exact hP _ he
  have hLarge (p : ℕ) (hp : p∈S) : B+V p+1≤c p := by
    simp only [c,if_pos hp]
    exact Nat.le_mul_of_pos_left _ (rowPeriod_pos hQ a p)
  refine ⟨w,b,hw,?_,?_,?_⟩
  · intro p hp
    have hl := hLarge p hp
    change B<a p+c p-V p-(a p-V p)
    omega
  · apply Nat.eq_of_factorization_eq (den_pos hw).ne'
      (Nat.mul_pos (den_pos hm) (pow_prod_pos (fun p hp => hP p (hS hp)) _)).ne'
    intro p
    change v p (Den w)=v p (Den m*PowProd S b)
    rw [den_v hw (sig_pos hw),v_mul (den_pos hm) (pow_prod_pos (fun p hp=>hP p (hS hp)) _),
      den_v hm (sig_pos hm)]
    change v p (PowProd P (fun p=>a p+c p))-v p (sig w) =
      v p (PowProd P a)-V p+v p (PowProd S b)
    rw [powprod_v hP,powprod_v hP,powprod_v (fun p hp=>hP p (hS hp))]
    by_cases hs : p∈S
    · have hp := hS hs
      simp only [if_pos hp,if_pos hs,hV p hp]
      have hl := hLarge p hs
      change a p+c p-V p=a p-V p+(a p+c p-V p-(a p-V p))
      omega
    · by_cases hp : p∈P
      · simp [hs,hp,hV p hp,c]
      · simp [hs,hp]
  · intro p hp hd
    by_contra h
    exact support_not_dvd hP _ hp h hd

theorem activate_existing {m : ℕ} (hm : 0<m) {S : Finset ℕ}
    (hS : S⊆m.primeFactors) (B : ℕ) :
    ∃ w : ℕ, ∃ b : ℕ → ℕ, 0<w ∧
      (∀ p∈S, B<b p) ∧ Den w=Den m*PowProd S b ∧
      (∀ p : ℕ, p.Prime → p∣w → p∣m) := by
  let P := m.primeFactors
  let a := m.factorization
  have hP : PrimeSet P := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hEq : PowProd P a=m := (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  obtain ⟨w,b,hw,hB,hD,hW⟩ := activate_rows hP hS a B
  rw [hEq] at hD
  exact ⟨w,b,hw,hB,hD,fun p hp hd => (Nat.mem_primeFactors.mp (hW p hp hd)).2.1⟩

/-- For any seed and any added primes, their exponents contain a whole
independent box of progressions (whether previously fresh or canceled
in the seed). No prime outside seed support plus S is needed. -/
theorem arbitrary_prime_box {m : ℕ} (hm : 0<m) {S : Finset ℕ} (hS : PrimeSet S)
    (ε : ℕ → ℕ) (hε : ∀ p∈S, ε p<2) (B : ℕ) :
    ∃ (b : ℕ → ℕ) (T : ℕ), 0<T ∧ Even T ∧
      (∀ p∈S, B<b p ∧ (¬p∣m → b p%2=ε p)) ∧
      ∀ k : ℕ → ℕ, ∃ w : ℕ, 0<w ∧ Den w=Den m*PowProd S (fun p => b p+T*k p) ∧
        (∀ p : ℕ, p.Prime → p∣w → p∣m ∨ p∈S) := by
  classical
  let P := m.primeFactors
  let A := S∩P
  let F := S\P
  have hAS : A⊆P := Finset.inter_subset_right
  have hFS : F⊆S := Finset.sdiff_subset
  obtain ⟨u,a,hu,hA,hD,hU⟩ := activate_existing hm hAS B
  have hFq (p : ℕ) (hp : p∈F) : ¬p∣u := by
    intro hd
    have hh := hU p (hS p (hFS hp)) hd
    exact ((Finset.mem_sdiff.mp hp).2)
      (Nat.mem_primeFactors.mpr ⟨hS p (hFS hp),hh,hm.ne'⟩)
  obtain ⟨f,T,ht,he,hB,hBox⟩ := fresh_prime_box hu (fun p hp => hS p (hFS hp)) hFq
    ε (fun p hp => hε p (hFS hp)) B
  obtain ⟨v₀,hv,hvD,hvS⟩ := hBox (fun _=>0)
  have hV : Den v₀=Den u*PowProd F f := by simpa using hvD
  let b : ℕ → ℕ := fun p => if p∈P then a p else f p
  have hAF : Disjoint A F := by
    apply Finset.disjoint_left.mpr
    intro p hp hpf
    exact (Finset.mem_sdiff.mp hpf).2 ((Finset.mem_inter.mp hp).2)
  have hCover : A ∪ F=S := by
    ext p
    by_cases h : p∈P <;> simp [A,F,h]
  have hProd : PowProd A a*PowProd F f=PowProd S b := by
    unfold PowProd
    rw [←hCover,Finset.prod_union hAF]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      simp [b,(Finset.mem_inter.mp hp).2]
    · apply Finset.prod_congr rfl
      intro p hp
      simp [b,(Finset.mem_sdiff.mp hp).2]
  rw [hD,mul_assoc,hProd] at hV
  have hLower (p : ℕ) (hp : p∈S) : B<b p := by
    by_cases hh : p∈P
    · simpa [b,hh] using hA p (Finset.mem_inter.mpr ⟨hp,hh⟩)
    · simpa [b,hh] using (hB p (Finset.mem_sdiff.mpr ⟨hp,hh⟩)).1
  have hContains : S⊆(Den v₀).primeFactors := by
    intro p hp
    have hpV : p∣Den v₀ := by
      rw [hV]
      apply dvd_mul_of_dvd_right
      exact (dvd_pow_self _ (by have := hLower p hp; omega)).trans (Finset.dvd_prod_of_mem _ hp)
    exact Nat.mem_primeFactors.mpr ⟨hS p hp,hpV,(den_pos hv).ne'⟩
  obtain ⟨K,hK,hKe,hgrow⟩ := grow_denominator hv
  refine ⟨b,K,hK,hKe,?_,?_⟩
  · intro p hp
    refine ⟨hLower p hp,fun h => ?_⟩
    have hh : p∉P := fun hi => h (Nat.mem_primeFactors.mp hi).2.1
    simpa [b,hh] using (hB p (Finset.mem_sdiff.mpr ⟨hp,hh⟩)).2
  · intro k
    let j : ℕ → ℕ := fun p=>if p∈S then k p else 0
    obtain ⟨w,hw,hW,hSupp⟩ := hgrow j
    have hJK : PowProd (Den v₀).primeFactors (fun p => K*j p) = PowProd S (fun p=>K*k p) := by
      unfold PowProd
      calc
        _ = ∏ p ∈ S, p^(K*j p) := by
          symm
          apply Finset.prod_subset hContains
          intro p _ hp
          simp [j,hp]
        _ = _ := by
          apply Finset.prod_congr rfl
          intro p hp
          simp [j,hp]
    refine ⟨w,hw,?_,?_⟩
    · rw [hW,hJK,hV,mul_assoc,←pow_prod_add]
    · intro p hp hd
      rcases hvS p hp (hSupp p hp hd) with h|h
      · exact Or.inl (hU p hp h)
      · exact Or.inr (hFS h)

#print axioms activate_existing
#print axioms arbitrary_prime_box
end ActivateSupport
