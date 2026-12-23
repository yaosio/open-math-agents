import OppositeSeeds

namespace CrossFundedFlip
open scoped BigOperators
open Phase19 ChargeArithmetic RankCarry PeriodicAdjoin DenominatorGrid OppositeSeeds

/-- A block paid by the shifted seed itself may send nonzero charges to
old primes: exactly those charges can be absorbed as exponent increases. -/
theorem paid_absorbed_seed {m M H : ℕ} {c : ℕ → ℕ} (hm : 0<m) (hM : 0<M) (hH : 0<H)
    (hC : M.Coprime H) (hFund : H∣sig M)
    (hMv : ∀ p, v p M=v p m+c p) (hc : ∀ p, v p m=0 → c p=0)
    (hs : ∀ p, v p m≠0 → v p (sig M)=v p (sig m))
    (hh : ∀ p, v p m≠0 → v p (sig H)=c p) :
    Den (M*H)=Den m := by
  have hw : 0<M*H := Nat.mul_pos hM hH
  apply Nat.eq_of_factorization_eq (den_pos hw).ne' (den_pos hm).ne'
  intro p
  change v p (Den (M*H))=v p (Den m)
  rw [den_v hw (sig_pos hw),den_v hm (sig_pos hm),sigmul hC,
    v_mul hM hH,v_mul (sig_pos hM) (sig_pos hH),hMv]
  by_cases h : v p m=0
  · have hf : v p H≤v p (sig M) := (Nat.factorization_le_iff_dvd hH.ne'
      (sig_pos hM).ne').mpr hFund p
    rw [hc _ h,h]
    omega
  · have hp : p.Prime := by
      by_contra hn
      exact h (Nat.factorization_eq_zero_of_not_prime _ hn)
    have hd : p∣M := Nat.dvd_of_factorization_pos (by change v p M≠0; rw [hMv]; omega)
    have hH0 : v p H=0 := factorization_coprime_zero hp (hC.coprime_dvd_left hd)
    rw [hH0,hs p h,hh p h]
    omega

theorem paid_absorbed_flip {m M H q : ℕ} {c : ℕ → ℕ} (hm : 0<m) (hM : 0<M) (hH : 0<H)
    (hq : q.Prime) (hC : M.Coprime H) (hFund : H∣sig M)
    (hMv : ∀ p, v p M=v p m+c p) (hc : ∀ p, v p m=0 → c p=0)
    (hs : ∀ p, p=q ∨ v p m≠0 → v p (sig M)=v p (sig m))
    (hh : ∀ p, v p m≠0 → v p (sig H)=c p)
    (hR : ∀ p, p.Prime → p∣m → p∣q+1)
    (hRH : ∀ p, p.Prime → p∣H → p∣q+1) (hOdd : Odd (v q (sig H))) (b : ℕ) :
    ∃ w : ℕ, 0<w ∧ Den w=Den m*q^b ∧ (∀ p, p.Prime → p∣w → p∣m ∨ p∣H ∨ p=q) := by
  have hCarry : Den (M*H)=Den m :=
    paid_absorbed_seed hm hM hH hC hFund hMv hc (fun p hp => hs p (Or.inr hp)) hh
  have hSupp (p : ℕ) (hp : p.Prime) (hd : p∣M) : p∣m := by
    by_contra h
    have h0 : v p m=0 := Nat.factorization_eq_zero_of_not_dvd h
    have h1 : 1≤v p M := (hp.dvd_iff_one_le_factorization hM.ne').mp hd
    rw [hMv,hc _ h0,h0] at h1
    omega
  have hNo : ¬q∣q+1 := by
    intro hd
    have hh := Nat.dvd_sub hd (dvd_refl q)
    have h1 : q+1-q=1 := by omega
    exact hq.not_dvd_one (h1 ▸ hh)
  have hqm : ¬q∣m := fun h => hNo (hR q hq h)
  have hqs : ¬q∣M*H := fun h => (hq.dvd_mul.mp h).elim
    (fun hm' => hqm (hSupp q hq hm')) (fun hh' => hNo (hRH q hq hh'))
  have hRS (p : ℕ) (hp : p.Prime) (hd : p∣M*H) : p∣q+1 :=
    (hp.dvd_mul.mp hd).elim (fun h => hR p hp (hSupp p hp h)) (hRH p hp)
  have hOdd' : Even (v q (sig m)) ↔ Odd (v q (sig (M*H))) := by
    rw [sigmul hC,v_mul (sig_pos hM) (sig_pos hH),hs q (Or.inl rfl),
      Nat.even_iff,Nat.odd_iff]
    rw [Nat.odd_iff] at hOdd
    omega
  obtain ⟨w,hw,hO,hWS⟩ := two_seeds_all_exponents hm (Nat.mul_pos hM hH) hq
    hqm hqs hCarry hR hRS hOdd' b
  refine ⟨w,hw,hO,?_⟩
  intro p hp hd
  rcases hWS p hp hd with h|h|h
  · exact Or.inl h
  · rcases hp.dvd_mul.mp h with h|h
    · exact Or.inl (hSupp p hp h)
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Funding certified by one unchanged prime row of the old seed. -/
theorem source_funds {P : Finset ℕ} (hP : PrimeSet P) {s H : ℕ} (hS : s∈P)
    (a c : ℕ → ℕ) (hQuiet : c s=0) (hPaid : H∣G s (a s+1)) :
    H∣sig (PowProd P (fun p => a p+c p)) := by
  rw [sigma_product hP]
  have hF : H∣G s (a s+c s+1) := by rwa [hQuiet,add_zero]
  exact hF.trans (Finset.dvd_prod_of_mem _ hS)

#print axioms paid_absorbed_seed
#print axioms paid_absorbed_flip
#print axioms source_funds

/-- A block may be funded jointly by any subset of unchanged rows. -/
theorem unchanged_sources_fund {P S : Finset ℕ} (hP : PrimeSet P)
    (hSP : S⊆P) {H : ℕ} (a c : ℕ → ℕ) (hQuiet : ∀ s∈S, c s=0)
    (hPaid : H∣∏ s ∈ S, G s (a s+1)) :
    H∣sig (PowProd P (fun p => a p+c p)) := by
  rw [sigma_product hP]
  have hEq : (∏ s ∈ S, G s (a s+c s+1)) = ∏ s ∈ S, G s (a s+1) := by
    apply Finset.prod_congr rfl
    intro s hs
    rw [hQuiet s hs,add_zero]
  have hf : H∣∏ s ∈ S, G s (a s+c s+1) := by rwa [hEq]
  exact hf.trans (Finset.prod_dvd_prod_of_subset S P (fun s => G s (a s+c s+1)) hSP)

#print axioms unchanged_sources_fund
end CrossFundedFlip
