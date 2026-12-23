import PhaseMask

namespace FlexibleResidues
open Phase19 ChargeArithmetic RankCarry PeriodicAdjoin ChargePeriods BothParities DenominatorGrid
open scoped BigOperators

theorem progression_hits {u s H e B : ℕ} (hs : 0<s) (hH : 0<H) (hc : s.Coprime H) :
    ∃ i : ℕ, B<u+s*i ∧ (u+s*i) ≡ e [MOD H] := by
  let Z := (Nat.chineseRemainder hc u e)
  let K := s*H*(u+B+1)
  let X := Z.val+K
  have hZs : Z.val ≡ u [MOD s] := Z.prop.1
  have hZH : Z.val ≡ e [MOD H] := Z.prop.2
  have hKs : K ≡ 0 [MOD s] := by
    change K%s=0%s
    rw [Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd ((dvd_mul_right s H).trans (dvd_mul_right _ _))
  have hKH : K ≡ 0 [MOD H] := by
    change K%H=0%H
    rw [Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd ((dvd_mul_left H s).trans (dvd_mul_right _ _))
  have hXs : X ≡ u [MOD s] := by simpa [X] using hZs.add hKs
  have hXH : X ≡ e [MOD H] := by simpa [X] using hZH.add hKH
  have hLarge : u+B+1≤K := Nat.le_mul_of_pos_left _ (Nat.mul_pos hs hH)
  have hux : u≤X := by change u≤Z.val+K; omega
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' hux).mp hXs.symm
  have hX : X=u+s*i := by omega
  refine ⟨i,?_,hX ▸ hXH⟩
  rw [←hX]
  change B<Z.val+K
  omega

/-- If a requested odd modulus avoids old support primes and the
predecessors of old support primes, any requested residue and either
parity are simultaneously possible above every finite bound. -/
theorem adjoin_residue {m q H e ε B : ℕ} (hm : 0<m) (hq : q.Prime) (hqm : ¬q∣m)
    (hH : 0<H) (hH2 : H.Coprime 2)
    (hAway : ∀ p : ℕ, p.Prime → p∣m → H.Coprime p ∧ H.Coprime (p-1))
    (hε : ε<2) :
    ∃ w b : ℕ, 0<w ∧ B<b ∧ b%2=ε ∧ b ≡ e [MOD H] ∧ Den w=Den m*q^b ∧
      (∀ p : ℕ, p.Prime → p∣w → p∣m ∨ p=q) := by
  classical
  let P := m.primeFactors
  let a := m.factorization
  let R : ℕ := BaseProd P
  let U : ℕ := ∏ p ∈ P, (p-1)
  let T := 2*(R*U)
  have hP : PrimeSet P := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hn : q∉P := fun h => hqm (Nat.mem_primeFactors.mp h).2.1
  have hR : 0<R := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hU : 0<U := Finset.prod_pos (fun p hp => Nat.sub_pos_of_lt (hP p hp).one_lt)
  have hT : 0<T := Nat.mul_pos (by decide) (Nat.mul_pos hR hU)
  have he : Even T := even_iff_two_dvd.mpr (dvd_mul_right _ _)
  have hFund (p : ℕ) (hp : p∈P) : p∣G q T := by
    have hqnp : ¬p∣q := by
      intro hd
      have hh := (Nat.dvd_prime hq).mp hd
      rcases hh with h|h
      · exact (hP p hp).ne_one h
      · exact hn (h ▸ hp)
    have hF := (mod_one_iff_dvd_sub_one (hP p hp).one_lt (pow_pos hq.pos _)).mpr
      (natural_fermat (hP p hp) hq.pos hqnp)
    have hh : p∣G (q^(p-1)) p := by
      apply Nat.dvd_of_mod_eq_zero
      rw [G_mod_one (hP p hp).one_lt hF,Nat.mod_self]
    have hrow : p∣G q ((p-1)*p) := by
      rw [G_times]
      exact dvd_mul_of_dvd_right hh _
    have hr : p∣R := Finset.dvd_prod_of_mem _ hp
    have hu : p-1∣U := Finset.dvd_prod_of_mem _ hp
    have hpT : (p-1)*p∣T := dvd_mul_of_dvd_right
      (by simpa only [mul_comm] using Nat.mul_dvd_mul hr hu) _
    obtain ⟨K,hK⟩ := hpT
    rw [hK]
    exact period_funding hrow
  have hMod (p : ℕ) (hp : p∈P) : q^T%p=1 := by
    apply (mod_one_iff_dvd_sub_one (hP p hp).one_lt (pow_pos hq.pos _)).mpr
    rw [←G_sub_one _ _ hq.one_lt.le]
    exact dvd_mul_of_dvd_right (hFund p hp) _
  have ha : ∀ p∈P, 0<a p := fun p hp =>
    ((hP p hp).dvd_iff_one_le_factorization hm.ne').mp (Nat.mem_primeFactors.mp hp).2.1
  have hEq : PowProd P a=m := (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  obtain ⟨u,b,s,t,hu,hb,hs,ht,hse,hte,hOpp,hC,h1,h2⟩ :=
    exact_given_return hP hq hn hT he hMod hFund a ha
  have hHR : H.Coprime R := Nat.Coprime.prod_right (fun p hp =>
    (hAway p (hP p hp) (Nat.mem_primeFactors.mp hp).2.1).1)
  have hHU : H.Coprime U := Nat.Coprime.prod_right (fun p hp =>
    (hAway p (hP p hp) (Nat.mem_primeFactors.mp hp).2.1).2)
  obtain ⟨hHs,hHt⟩ := hC H (hH2.mul_right (hHR.mul_right hHU)) hHR
  have hse' := Nat.even_iff.mp hse
  have hte' := Nat.even_iff.mp hte
  have hOpp' : u%2=0 ↔ b%2=1 := by simpa only [Nat.even_iff,Nat.odd_iff] using hOpp
  rw [hEq] at h1 h2
  by_cases h : u%2=ε
  · obtain ⟨i,hB,hE⟩ := progression_hits (u:=u) (e:=e) (B:=B) hs hH hHs.symm
    obtain ⟨w,hw,hD,hS⟩ := h1 i
    refine ⟨w,u+s*i,hw,hB,?_,hE,hD,hS⟩
    simp [Nat.add_mod,Nat.mul_mod,h,hse',Nat.mod_eq_of_lt hε]
  · have hh : b%2=ε := by omega
    obtain ⟨i,hB,hE⟩ := progression_hits (u:=b) (e:=e) (B:=B) ht hH hHt.symm
    obtain ⟨w,hw,hD,hS⟩ := h2 i
    refine ⟨w,b+t*i,hw,hB,?_,hE,hD,hS⟩
    simp [Nat.add_mod,Nat.mul_mod,hh,hte',Nat.mod_eq_of_lt hε]

theorem adjoin_large_prime_power_residue {m q k e ε B : ℕ} (hm : 0<m) (hq : q.Prime)
    (hq2 : 2<q) (hOld : ∀ p : ℕ, p.Prime → p∣m → p<q) (hε : ε<2) :
    ∃ w b : ℕ, 0<w ∧ B<b ∧ b%2=ε ∧ b ≡ e [MOD q^k] ∧ Den w=Den m*q^b ∧
      (∀ p : ℕ, p.Prime → p∣w → p∣m ∨ p=q) := by
  have hf : ¬q∣m := fun h => (lt_irrefl q) (hOld q hq h)
  have h2 : (q^k).Coprime 2 :=
    ((hq.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hq2) (Nat.le_of_dvd (by decide) h))).pow_left _)
  refine adjoin_residue hm hq hf (pow_pos hq.pos _) h2 ?_ hε
  intro p hp hd
  have hl := hOld p hp hd
  have h₁ : ¬q∣p := fun h => (not_le_of_gt hl) (Nat.le_of_dvd hp.pos h)
  have h₂ : ¬q∣p-1 := fun h =>
    (not_le_of_gt (show p-1<q by omega)) (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h)
  exact ⟨(hq.coprime_iff_not_dvd.mpr h₁).pow_left _,(hq.coprime_iff_not_dvd.mpr h₂).pow_left _⟩

#print axioms adjoin_residue
#print axioms adjoin_large_prime_power_residue

/-- Growing fresh primes can independently hit any prescribed residue
modulo their own powers, while prescribing parity and using no
additional witness primes. -/
theorem add_ascending_residues (L : List ℕ) (hLt : L.Pairwise (·<·))
    (hP : ∀ p∈L, p.Prime) (h2 : ∀ p∈L, 2<p)
    {m : ℕ} (hm : 0<m)
    (hOld : ∀ q∈L, ∀ p : ℕ, p.Prime → p∣m → p<q)
    (k e ε : ℕ → ℕ) (hε : ∀ p∈L, ε p<2) (B : ℕ) :
    ∃ w : ℕ, ∃ b : ℕ → ℕ, 0<w ∧
      (∀ p∈L, B<b p ∧ b p%2=ε p ∧ b p ≡ e p [MOD p^(k p)]) ∧
      Den w=Den m*(L.map (fun p => p^b p)).prod ∧
      (∀ p : ℕ, p.Prime → p∣w → p∣m ∨ p∈L) := by
  classical
  induction L generalizing m with
  | nil =>
    refine ⟨m,fun _=>0,hm,by simp,by simp,?_⟩
    exact fun _ _ h => Or.inl h
  | cons p L ih =>
    have hp := hP p (by simp)
    obtain ⟨w,b,hw,hb,hbε,hbE,hD,hW⟩ := adjoin_large_prime_power_residue
      (k:=k p) (e:=e p) (ε:=ε p) (B:=B) hm hp (h2 p (by simp))
      (hOld p (by simp)) (hε p (by simp))
    have hTail (q : ℕ) (hq : q∈L) (r : ℕ) (hr : r.Prime) (hd : r∣w) : r<q := by
      rcases hW r hr hd with h₁|h₂
      · exact hOld q (List.mem_cons_of_mem _ hq) r hr h₁
      · exact h₂ ▸ (List.pairwise_cons.mp hLt).1 q hq
    obtain ⟨W,c,hW0,hC,hOut,hS⟩ := ih (List.pairwise_cons.mp hLt).2
      (fun r hr => hP r (List.mem_cons_of_mem _ hr))
      (fun r hr => h2 r (List.mem_cons_of_mem _ hr)) hw hTail
      (fun r hr => hε r (List.mem_cons_of_mem _ hr))
    let f : ℕ → ℕ := fun r => if r=p then b else c r
    have hne (r : ℕ) (hr : r∈L) : r≠p := by
      have ht := (List.pairwise_cons.mp hLt).1 r hr
      omega
    refine ⟨W,f,hW0,?_,?_,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with he|he
      · subst r; simpa [f] using And.intro hb (And.intro hbε hbE)
      · simpa [f,hne r he] using hC r he
    · have hMap : L.map (fun r => r^f r)=L.map (fun r => r^c r) := by
        apply List.map_congr_left
        intro r hr
        simp [f,hne r hr]
      rw [hOut,hD,List.map_cons,List.prod_cons,hMap,←mul_assoc]
      simp [f]
    · intro r hr hd
      rcases hS r hr hd with h|h
      · rcases hW r hr h with h'|h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons.mpr (Or.inl h'))
      · exact Or.inr (List.mem_cons_of_mem _ h)

#print axioms add_ascending_residues
end FlexibleResidues
