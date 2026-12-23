import ChargePeriods

namespace BothParities
open Phase19 ChargeArithmetic CrossCarry RankCarry PeriodicAdjoin ChargePeriods
open scoped BigOperators

theorem return_mul {p q T : ℕ} (hp : p.Prime) (hOne : q^T%p=1) (k : ℕ) :
    q^(T*k)%p=1 := by
  rw [pow_mul,Nat.pow_mod,hOne,one_pow,Nat.mod_eq_of_lt hp.one_lt]

theorem exact_active_mul {p q T k : ℕ} (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q)
    (hT : 0<T) (he : Even T) (hOne : q^T%p=1) (hk : 0<k) :
    v p (G q (T*k)) = v p (G q T) + v p k := by
  obtain ⟨J,hJ,hJc⟩ := exact_factor hp hk.ne'
  have hJ0 : 0<J := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,mul_zero] at hJ
    exact hk.ne' hJ
  have hJm : J%p≠0 := by
    intro hz
    exact hJc (Nat.dvd_of_mod_eq_zero hz)
  have hQuiet : v p (G (q^T) J)=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hJm
      ((G_mod_one hp.one_lt hOne J).symm.trans (Nat.mod_eq_zero_of_dvd hd)))
  have hBase : v p (G q (T*J)) = v p (G q T) := by
    rw [G_times,v_mul (Gpos _ _ hT) (Gpos _ _ hJ0),hQuiet,add_zero]
  have hLift (i : ℕ) : v p (G q (T*J*p^i)) = v p (G q T)+i := by
    induction i with
    | zero => simpa using hBase
    | succ i ih =>
      have hPos : 0<T*J*p^i := Nat.mul_pos (Nat.mul_pos hT hJ0) (pow_pos hp.pos _)
      have hEv : Even (T*J*p^i) := (he.mul_right _).mul_right _
      have hR : q^(T*J*p^i)%p=1 := by
        rw [mul_assoc]
        exact return_mul hp hOne _
      have hL := G_lift_charge_p hp hq hPos hc hR hEv
      change v p (G q ((T*J*p^i)*p)) = v p (G q (T*J*p^i))+1 at hL
      rw [pow_succ,←mul_assoc,hL,ih,Nat.add_assoc]
  have hx : T*k=T*J*p^(v p k) := by
    calc
      T*k = T*(p^(v p k)*J) := congrArg (T*·) hJ
      _ = _ := by ring
  rw [hx,hLift]

theorem support_not_dvd {P : Finset ℕ} (hP : PrimeSet P) (a : ℕ → ℕ) {q : ℕ}
    (hq : q.Prime) (hn : q∉P) :
    ¬q∣PowProd P a := by
  intro h
  have hv := (hq.dvd_iff_one_le_factorization (pow_prod_pos hP a).ne').mp h
  change 1 ≤ v q (PowProd P a) at hv
  rw [powprod_v hP,if_neg hn] at hv
  omega

theorem exact_given_return {P : Finset ℕ} (hP : PrimeSet P) {q T : ℕ} (hq : q.Prime)
    (hn : q∉P) (hT : 0<T) (hEven : Even T)
    (hOne : ∀ p∈P, q^T%p=1) (hFund : ∀ p∈P, p∣G q T)
    (a : ℕ → ℕ) (ha : ∀ p∈P, 0<a p) :
    ∃ u v₀ s t : ℕ, 0<u ∧ 0<v₀ ∧ 0<s ∧ 0<t ∧ Even s ∧ Even t ∧
      (Even u ↔ Odd v₀) ∧
      (∀ H : ℕ, H.Coprime T → H.Coprime (BaseProd P) → H.Coprime s ∧ H.Coprime t) ∧
      (∀ i : ℕ, ∃ w : ℕ, 0<w ∧ ((sig w:ℚ)/(w:ℚ)).den =
        ((sig (PowProd P a):ℚ)/(PowProd P a:ℚ)).den*q^(u+s*i) ∧ (∀ p : ℕ, p.Prime → p∣w → p∣PowProd P a ∨ p=q)) ∧
      (∀ i : ℕ, ∃ w : ℕ, 0<w ∧ ((sig w:ℚ)/(w:ℚ)).den =
        ((sig (PowProd P a):ℚ)/(PowProd P a:ℚ)).den*q^(v₀+t*i) ∧ (∀ p : ℕ, p.Prime → p∣w → p∣PowProd P a ∨ p=q)) := by
  classical
  let m := PowProd P a
  let j := v q (sig m)
  let R : ℕ := BaseProd P
  let A : ℕ → ℕ := fun p => v p (G q T)
  let C : ℕ → ℕ := fun p => rowPeriod (insert q P) a p * (A p+1)
  let E : ℕ → ℕ := fun p => C p - A p
  let K := PowProd P E
  let D := T*K
  let n₀ := j+2
  have hm : 0<m := pow_prod_pos hP a
  have hR : 0<R := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hK : 0<K := pow_prod_pos hP E
  have hD : 0<D := Nat.mul_pos hT hK
  have hDEven : Even D := hEven.mul_right _
  have hn0 : 0<n₀ := by dsimp [n₀]; omega
  have hcge (p : ℕ) : A p≤C p := by
    have hQ : PrimeSet (insert q P) := by
      intro r hr
      rcases Finset.mem_insert.mp hr with h|h
      · exact h ▸ hq
      · exact hP _ h
    have hV := rowPeriod_pos hQ a p
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hV)
  have hqm : ¬q∣m := support_not_dvd hP a hq hn
  let u := T*n₀-j
  let v₀ := D*(1+R*n₀)-j-1
  have hTu : j+2≤T*n₀ := by
    change n₀≤T*n₀
    exact Nat.le_mul_of_pos_left _ hT
  have hDv : j+3≤D*(1+R*n₀) := by
    have h₁ : n₀≤R*n₀ := Nat.le_mul_of_pos_left _ hR
    have h₂ : D*(1+R*n₀)≥1+R*n₀ := Nat.le_mul_of_pos_left _ hD
    have hh : n₀=j+2 := rfl
    omega
  refine ⟨u,v₀,T,D*R,by dsimp [u]; omega,by dsimp [v₀]; omega,
    hT,Nat.mul_pos hD hR,hEven,hDEven.mul_right _,?_,?_,?_,?_⟩
  · have hu : u+j=T*n₀ := by dsimp [u]; omega
    have hv : v₀+j+1=D*(1+R*n₀) := by dsimp [v₀]; omega
    have hUe : (u+j)%2=0 := Nat.even_iff.mp (hu ▸ hEven.mul_right n₀)
    have hVe : (v₀+j+1)%2=0 := Nat.even_iff.mp (hv ▸ hDEven.mul_right (1+R*n₀))
    rw [Nat.even_iff,Nat.odd_iff]
    omega
  · intro H hHT hHR
    have hHK : H.Coprime K := coprime_pow_prod_right hHR E
    exact ⟨hHT,(hHT.mul_right hHK).mul_right hHR⟩
  · intro i
    let b := u+T*i
    have hL : b+j+1=1+T*(n₀+i) := by
      have hu0 : u+j=T*n₀ := by dsimp only [u]; omega
      change u+T*i+j+1=1+T*(n₀+i)
      rw [Nat.mul_add]
      omega
    apply rebalanced_support (M:=m) (c:=fun _=>0) hq hm hm hqm (by simp) (by simp) (by simp)
    intro p hp
    have hpP : p∈P := by
      by_contra hh
      apply hp
      change v p (PowProd P a)=0
      rw [powprod_v hP,if_neg hh]
    have hBase : p ∣ G q T := by
      exact hFund p hpP
    change v p (G q (b+j+1))=0
    rw [hL,Gadd]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hF := period_funding (K:=n₀+i) hBase
    have hh := Nat.dvd_sub hd (dvd_mul_of_dvd_right hF (q^1))
    rw [Nat.add_sub_cancel] at hh
    exact (hP p hpP).not_dvd_one (by simpa [G] using hh)
  · intro i
    let b := v₀+D*R*i
    let k := K*(1+R*(n₀+i))
    let M := PowProd P (fun p => a p+C p)
    have hOddK : 0<k := Nat.mul_pos hK (by positivity)
    have hL : b+j+1=T*k := by
      have hId : D*(1+R*(n₀+i))=D*(1+R*n₀)+D*R*i := by ring
      have hv0 : v₀+j+1=D*(1+R*n₀) := by dsimp only [v₀]; omega
      calc
        b+j+1 = D*(1+R*n₀)+D*R*i := by
          change v₀+D*R*i+j+1=_
          omega
        _ = D*(1+R*(n₀+i)) := hId.symm
        _ = T*k := by dsimp only [D,k]; ring
    let c : ℕ → ℕ := fun p => if p∈P then C p else 0
    apply rebalanced_support (M:=M) (c:=c) hq hm (pow_prod_pos hP _) hqm
    · intro p
      change v p (PowProd P (fun p => a p+C p)) = v p (PowProd P a)+c p
      rw [powprod_v hP,powprod_v hP]
      by_cases hh : p∈P <;> simp [hh,c]
    · intro p hp
      by_cases hh : p∈P
      · have hzero : a p=0 := by
          change v p (PowProd P a)=0 at hp
          rw [powprod_v hP,if_pos hh] at hp
          exact hp
        exact False.elim ((Nat.ne_of_gt (ha p hh)) hzero)
      · simp [c,hh]
    · intro p hp
      apply stable_sigma hP hq a C (fun r hr => dvd_mul_right _ _)
      rcases hp with eq|hn0'
      · simp [eq]
      · apply Finset.mem_insert_of_mem
        by_contra hh
        apply hn0'
        change v p (PowProd P a)=0
        rw [powprod_v hP,if_neg hh]
    · intro p hp
      have hpP : p∈P := by
        by_contra hh
        apply hp
        change v p (PowProd P a)=0
        rw [powprod_v hP,if_neg hh]
      have hpPdiv : p∣R := Finset.dvd_prod_of_mem _ hpP
      have hNu : ¬p∣1+R*(n₀+i) := by
        intro hd
        have hh := Nat.dvd_sub hd (dvd_mul_of_dvd_left hpPdiv (n₀+i))
        rw [Nat.add_sub_cancel] at hh
        exact (hP p hpP).not_dvd_one hh
      have hkv : v p k=E p := by
        unfold k
        rw [v_mul hK (by positivity)]
        have hh : v p (1+R*(n₀+i))=0 := Nat.factorization_eq_zero_of_not_dvd hNu
        rw [hh,add_zero]
        change v p (PowProd P E)=_
        rw [powprod_v hP,if_pos hpP]
      have hpq : p.Coprime q := (Nat.coprime_primes (hP p hpP) hq).mpr
        (fun he => hn (he ▸ hpP))
      change v p (G q (b+j+1))=c p
      rw [hL,exact_active_mul (hP p hpP) hq hpq hT hEven (hOne p hpP) hOddK,hkv]
      simp only [c,if_pos hpP]
      change A p+ (C p-A p)=C p
      have hh := hcge p
      omega


/-- Any previously realized denominator admits two entire arithmetic
progressions of new-prime exponents, one in each parity. The new prime
need only be absent from the old witness, not from its divisor sum. -/
theorem both_parity_progressions {m q : ℕ} (hm : 0<m) (hq : q.Prime) (hqm : ¬q∣m) :
    ∃ u v₀ s t : ℕ, 0<u ∧ 0<v₀ ∧ 0<s ∧ 0<t ∧ Even s ∧ Even t ∧
      (Even u ↔ Odd v₀) ∧
      (∀ i : ℕ, ∃ w : ℕ, 0<w ∧ ((sig w:ℚ)/(w:ℚ)).den =
        ((sig m:ℚ)/(m:ℚ)).den*q^(u+s*i) ∧ (∀ p : ℕ, p.Prime → p∣w → p∣m ∨ p=q)) ∧
      (∀ i : ℕ, ∃ w : ℕ, 0<w ∧ ((sig w:ℚ)/(w:ℚ)).den =
        ((sig m:ℚ)/(m:ℚ)).den*q^(v₀+t*i) ∧ (∀ p : ℕ, p.Prime → p∣w → p∣m ∨ p=q)) := by
  classical
  let P := m.primeFactors
  let a := m.factorization
  let R : ℕ := BaseProd P
  let T := (R.totient*R)*2
  have hP : PrimeSet P := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hn : q∉P := fun h => hqm (Nat.mem_primeFactors.mp h).2.1
  have hR : 0<R := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hC : q.Coprime R := Nat.Coprime.prod_right (fun p hp =>
    (Nat.coprime_primes hq (hP p hp)).mpr (fun he => hn (he ▸ hp)))
  have hTR : R∣G q T := period_funding (geom_return hC)
  have hF (p : ℕ) (hp : p∈P) : p∣G q T :=
    (Finset.dvd_prod_of_mem _ hp).trans hTR
  have he : Even T := even_iff_two_dvd.mpr (dvd_mul_left 2 _)
  have hT : 0<T := Nat.mul_pos (Nat.mul_pos (Nat.totient_pos.mpr hR) hR) (by decide)
  have hMod (p : ℕ) (hp : p∈P) : q^T%p=1 := by
    apply (mod_one_iff_dvd_sub_one (hP p hp).one_lt (pow_pos hq.pos _)).mpr
    rw [←G_sub_one _ _ hq.one_lt.le]
    exact dvd_mul_of_dvd_right (hF p hp) _
  have ha : ∀ p∈P, 0<a p := fun p hp =>
    (hP p hp).dvd_iff_one_le_factorization hm.ne' |>.mp (Nat.mem_primeFactors.mp hp).2.1
  have hEq : PowProd P a=m := (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  obtain ⟨u,b,s,t,hu,hb,hs,ht,hse,hte,hOpp,_,h1,h2⟩ :=
    exact_given_return hP hq hn hT he hMod hF a ha
  rw [hEq] at h1 h2
  exact ⟨u,b,s,t,hu,hb,hs,ht,hse,hte,hOpp,h1,h2⟩

/-- The same conclusion in the original explicit divisor-sum notation. -/
theorem both_parity_progressions_divisors {m q : ℕ} (hm : 0<m) (hq : q.Prime) (hqm : ¬q∣m) :
    ∃ u v₀ s t : ℕ, 0<u ∧ 0<v₀ ∧ 0<s ∧ 0<t ∧ Even s ∧ Even t ∧
      (Even u ↔ Odd v₀) ∧
      (∀ i : ℕ, ∃ w : ℕ, 0<w ∧ (((∑ d ∈ w.divisors,d : ℕ):ℚ)/(w:ℚ)).den =
        (((∑ d ∈ m.divisors,d : ℕ):ℚ)/(m:ℚ)).den*q^(u+s*i) ∧ (∀ p : ℕ, p.Prime → p∣w → p∣m ∨ p=q)) ∧
      (∀ i : ℕ, ∃ w : ℕ, 0<w ∧ (((∑ d ∈ w.divisors,d : ℕ):ℚ)/(w:ℚ)).den =
        (((∑ d ∈ m.divisors,d : ℕ):ℚ)/(m:ℚ)).den*q^(v₀+t*i) ∧ (∀ p : ℕ, p.Prime → p∣w → p∣m ∨ p=q)) := by
  simpa only [sig,ArithmeticFunction.sigma_one_apply] using both_parity_progressions hm hq hqm

#print axioms exact_active_mul
#print axioms exact_given_return
#print axioms both_parity_progressions_divisors
end BothParities
