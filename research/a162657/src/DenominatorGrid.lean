import BothParities

namespace DenominatorGrid
open Phase19 RankCarry PeriodicAdjoin ChargePeriods BothParities
open scoped BigOperators

abbrev Den (m : ℕ) : ℕ := ((sig m:ℚ)/(m:ℚ)).den

/-- Shift only nondeficient prime rows by periods. This raises exactly
the advertised denominator exponents and uses no new witness primes. -/
theorem grid_step {P : Finset ℕ} (hP : PrimeSet P) (a c : ℕ → ℕ)
    (hC : ∀ p∈P, rowPeriod (insert 2 P) a p ∣ c p)
    (hGood : ∀ p∈P, c p=0 ∨ v p (sig (PowProd P a)) ≤ a p) :
    Den (PowProd P (fun p => a p+c p)) = Den (PowProd P a) * PowProd P c := by
  let m := PowProd P a
  let M := PowProd P (fun p => a p+c p)
  let k := PowProd P c
  have hm : 0<m := pow_prod_pos hP _
  have hM : 0<M := pow_prod_pos hP _
  have hk : 0<k := pow_prod_pos hP _
  apply Nat.eq_of_factorization_eq (den_pos hM).ne'
    (Nat.mul_pos (den_pos hm) hk).ne'
  intro p
  change v p (Den M)=v p (Den m*k)
  rw [v_mul (den_pos hm) hk,den_v hm (sig_pos hm),den_v hM (sig_pos hM)]
  change v p (PowProd P (fun p => a p+c p)) - v p (sig M) =
    v p (PowProd P a) - v p (sig m) + v p (PowProd P c)
  rw [powprod_v hP,powprod_v hP,powprod_v hP]
  by_cases hp : p∈P
  · simp only [if_pos hp]
    have hSig : v p (sig M)=v p (sig m) :=
      stable_sigma hP Nat.prime_two a c hC (Finset.mem_insert_of_mem hp)
    rw [hSig]
    rcases hGood p hp with h|h
    · rw [h]; simp
    · change v p (sig m)≤a p at h
      omega
  · simp [hp]

/-- The denominator can be increased independently at all of its
existing primes along a common positive step. -/
theorem grow_denominator {m : ℕ} (hm : 0<m) :
    ∃ T : ℕ, 0<T ∧ Even T ∧ ∀ c : ℕ → ℕ,
    ∃ w : ℕ, 0<w ∧ Den w = Den m *
      PowProd (Den m).primeFactors (fun p => T*c p) ∧
      (∀ p : ℕ, p.Prime → p∣w → p∣m) := by
  classical
  let P := m.primeFactors
  let a := m.factorization
  let Q := (Den m).primeFactors
  let T := 2*(∏ p ∈ P, rowPeriod (insert 2 P) a p)
  have hP : PrimeSet P := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hEq : PowProd P a=m := (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  have hD : Den m∣m := by
    unfold Den
    rw [den_gcd hm]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hQP : Q⊆P := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h.1,h.2.1.trans hD,hm.ne'⟩
  have hTp : 0<T := Nat.mul_pos (by decide)
    (Finset.prod_pos fun p hp => rowPeriod_pos
      (fun r hr => by
        rcases Finset.mem_insert.mp hr with he|he
        · exact he ▸ Nat.prime_two
        · exact hP _ he) a p)
  refine ⟨T,hTp,even_iff_two_dvd.mpr (dvd_mul_right _ _),fun c => ?_⟩
  let d : ℕ → ℕ := fun p => if p∈Q then T*c p else 0
  let w := PowProd P (fun p => a p+d p)
  have hw : 0<w := pow_prod_pos hP _
  have hRow (p : ℕ) (hp : p∈P) : rowPeriod (insert 2 P) a p∣d p := by
    by_cases hh : p∈Q
    · simp only [d,if_pos hh]
      have hk : rowPeriod (insert 2 P) a p∣∏ r ∈ P, rowPeriod (insert 2 P) a r :=
        Finset.dvd_prod_of_mem _ hp
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hk 2) _
    · simp [d,hh]
  have hGood (p : ℕ) (hp : p∈P) : d p=0 ∨ v p (sig (PowProd P a))≤a p := by
    by_cases hh : p∈Q
    · right
      have hpD := (Nat.mem_primeFactors.mp hh).2.1
      have hv : 1≤v p (Den m) :=
        ((hP p hp).dvd_iff_one_le_factorization (den_pos hm).ne').mp hpD
      have hA := den_v hm (sig_pos hm) p
      have hB : v p m=a p := by rw [←hEq,powprod_v hP,if_pos hp]
      rw [hEq]
      change 1≤v p (((sig m:ℚ)/(m:ℚ)).den) at hv
      omega
    · left; simp [d,hh]
  have hK : PowProd P d = PowProd Q (fun p => T*c p) := by
    apply Nat.eq_of_factorization_eq (pow_prod_pos hP _).ne'
      (pow_prod_pos (fun p hp => hP p (hQP hp)) _).ne'
    intro p
    change v p (PowProd P d)=v p (PowProd Q (fun p => T*c p))
    rw [powprod_v hP,powprod_v (fun p hp => hP p (hQP hp))]
    by_cases hp : p∈Q
    · simp [d,hp,hQP hp]
    · by_cases hPp : p∈P <;> simp [d,hp,hPp]
  refine ⟨w,hw,?_,?_⟩
  · unfold w
    rw [grid_step hP a d hRow hGood,hEq,hK]
  · intro p hp hd
    by_contra hh
    have hn : p∉P := fun h => hh (Nat.mem_primeFactors.mp h).2.1
    exact support_not_dvd hP _ hp hn hd

theorem add_one_parity {m p B ε : ℕ} (hm : 0<m) (hp : p.Prime) (hn : ¬p∣m)
    (hε : ε<2) :
    ∃ w b : ℕ, 0<w ∧ B<b ∧ b%2=ε ∧ Den w=Den m*p^b ∧
      (∀ r : ℕ, r.Prime → r∣w → r∣m ∨ r=p) := by
  obtain ⟨u,v₀,s,t,hu,hv,hs,ht,hse,hte,hOpp,huAll,hvAll⟩ :=
    both_parity_progressions hm hp hn
  have hse' := Nat.even_iff.mp hse
  have hte' := Nat.even_iff.mp hte
  have hOpp' : u%2=0 ↔ v₀%2=1 := by simpa only [Nat.even_iff,Nat.odd_iff] using hOpp
  by_cases h : u%2=ε
  · obtain ⟨w,hw,hD,hS⟩ := huAll (B+1)
    have hl : B+1≤s*(B+1) := Nat.le_mul_of_pos_left _ hs
    refine ⟨w,u+s*(B+1),hw,by omega,?_,hD,hS⟩
    simp [Nat.add_mod,Nat.mul_mod,h,hse',Nat.mod_eq_of_lt hε]
  · have hh : v₀%2=ε := by omega
    obtain ⟨w,hw,hD,hS⟩ := hvAll (B+1)
    have hl : B+1≤t*(B+1) := Nat.le_mul_of_pos_left _ ht
    refine ⟨w,v₀+t*(B+1),hw,by omega,?_,hD,hS⟩
    simp [Nat.add_mod,Nat.mul_mod,hh,hte',Nat.mod_eq_of_lt hε]

theorem add_finite_parities (L : List ℕ) (hND : L.Nodup) (hP : ∀ p ∈ L, p.Prime)
    {m : ℕ} (hm : 0<m) (hf : ∀ p∈L, ¬p∣m) (ε : ℕ → ℕ) (hε : ∀ p∈L, ε p<2)
    (B : ℕ) :
    ∃ w : ℕ, ∃ b : ℕ → ℕ, 0<w ∧ (∀ p∈L, B<b p ∧ b p%2=ε p) ∧
      Den w=Den m*(L.map (fun p => p^b p)).prod ∧
      (∀ p : ℕ, p.Prime → p∣w → p∣m ∨ p∈L) := by
  classical
  induction L generalizing m with
  | nil =>
    refine ⟨m,fun _=>0,hm,by simp,by simp,?_⟩
    exact fun _ _ h => Or.inl h
  | cons p L ih =>
    have hp := hP p (by simp)
    obtain ⟨w,b,hw,hb,hbε,hD,hW⟩ :=
      add_one_parity hm hp (hf p (by simp)) (hε p (by simp))
    have hTail (r : ℕ) (hr : r∈L) : ¬r∣w := by
      intro h
      rcases hW r (hP r (List.mem_cons_of_mem _ hr)) h with h₁|h₂
      · exact hf r (List.mem_cons_of_mem _ hr) h₁
      · exact (List.nodup_cons.mp hND).1 (h₂ ▸ hr)
    obtain ⟨W,c,hW0,hC,hOut,hS⟩ := ih (List.nodup_cons.mp hND).2
      (fun r hr => hP r (List.mem_cons_of_mem _ hr)) hw hTail
      (fun r hr => hε r (List.mem_cons_of_mem _ hr))
    let e : ℕ → ℕ := fun r => if r=p then b else c r
    refine ⟨W,e,hW0,?_,?_,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with he|he
      · subst r; exact ⟨by simpa [e] using hb,by simpa [e] using hbε⟩
      · have hne : r≠p := fun hh => (List.nodup_cons.mp hND).1 (hh ▸ he)
        simpa [e,hne] using hC r he
    · have hMap : L.map (fun r => r^e r)=L.map (fun r => r^c r) := by
        apply List.map_inj_left.mpr
        intro r hr
        have hne : r≠p := fun hh => (List.nodup_cons.mp hND).1 (hh ▸ hr)
        simp [e,hne]
      rw [hOut,hD,List.map_cons,List.prod_cons,hMap,←mul_assoc]
      simp [e]
    · intro r hr hd
      rcases hS r hr hd with h|h
      · rcases hW r hr h with h'|h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons.mpr (Or.inl h'))
      · exact Or.inr (List.mem_cons_of_mem _ h)

#print axioms grow_denominator
#print axioms add_finite_parities

/-- Simultaneously adjoin any finite list of fresh primes. For arbitrary
prescribed parities there is a full Cartesian product of progressions
of their exponents. Every witness uses only old or explicitly adjoined
primes. The stride is not asserted uniform across seeds or parities. -/
theorem fresh_prime_box {m : ℕ} (hm : 0<m) {S : Finset ℕ} (hS : PrimeSet S)
    (hf : ∀ p∈S, ¬p∣m) (ε : ℕ → ℕ) (hε : ∀ p∈S, ε p<2) (B : ℕ) :
    ∃ (b : ℕ → ℕ) (T : ℕ), 0<T ∧ Even T ∧
      (∀ p∈S, B<b p ∧ b p%2=ε p) ∧
      ∀ c : ℕ → ℕ, ∃ w : ℕ, 0<w ∧
        Den w = Den m*PowProd S (fun p => b p+T*c p) ∧
        (∀ p : ℕ, p.Prime → p∣w → p∣m ∨ p∈S) := by
  classical
  let L : List ℕ := S.toList
  have hLS (p : ℕ) : p∈L ↔ p∈S := Finset.mem_toList
  have hn : L.Nodup := Finset.nodup_toList _
  obtain ⟨u,b,hu,hb,hD,hU⟩ := add_finite_parities L hn
    (fun p hp => hS p ((hLS p).mp hp)) hm (fun p hp => hf p ((hLS p).mp hp))
    ε (fun p hp => hε p ((hLS p).mp hp)) B
  have hB (p : ℕ) (hp : p∈S) : B<b p ∧ b p%2=ε p := hb p ((hLS p).mpr hp)
  have hProd : (L.map (fun p => p^b p)).prod=PowProd S b := by
    rw [←List.prod_toFinset _ hn]
    simp [L,PowProd]
  rw [hProd] at hD
  have hfacts : S⊆(Den u).primeFactors := by
    intro p hp
    have hpD : p∣Den u := by
      rw [hD]
      apply dvd_mul_of_dvd_right
      have h1 : p∣p^b p := dvd_pow_self _ (by have := (hB p hp).1; omega)
      exact h1.trans (Finset.dvd_prod_of_mem _ hp)
    exact Nat.mem_primeFactors.mpr ⟨hS p hp,hpD,(den_pos hu).ne'⟩
  obtain ⟨T,hT,he,hgrow⟩ := grow_denominator hu
  refine ⟨b,T,hT,he,hB,fun c => ?_⟩
  let k : ℕ → ℕ := fun p=>if p∈S then c p else 0
  obtain ⟨w,hw,hW,hSupp⟩ := hgrow k
  have hk : PowProd (Den u).primeFactors (fun p => T*k p) = PowProd S (fun p => T*c p) := by
    unfold PowProd
    calc
      _ = ∏ p ∈ S, p^(T*k p) := by
        symm
        apply Finset.prod_subset hfacts
        intro p _ hp
        simp [k,hp]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro p hp
        simp [k,hp]
  refine ⟨w,hw,?_,?_⟩
  · rw [hW,hk,hD,mul_assoc,←pow_prod_add]
  · intro p hp hd
    rcases hU p hp (hSupp p hp hd) with h|h
    · exact Or.inl h
    · exact Or.inr ((hLS p).mp h)

#print axioms fresh_prime_box
end DenominatorGrid
