import ActivateSupport

namespace OppositeSeeds
open Phase19 ChargeArithmetic RankCarry PeriodicAdjoin BothParities DenominatorGrid

theorem quiet_with_carry {m q b : ℕ} (hm : 0<m) (hq : q.Prime) (hqm : ¬q∣m)
    (hQuiet : ∀ p, p.Prime → p∣m → ¬p∣G q (b+v q (sig m)+1)) :
    ∃ w : ℕ, 0<w ∧ Den w=Den m*q^b ∧ (∀ p, p.Prime → p∣w → p∣m ∨ p=q) := by
  apply rebalanced_support (M:=m) (c:=fun _=>0) hq hm hm hqm (by simp) (by simp) (by simp)
  intro p hp
  have hd : p∣m := Nat.dvd_of_factorization_pos hp
  have hP : p.Prime := by
    by_contra hh
    exact hp (Nat.factorization_eq_zero_of_not_prime _ hh)
  exact Nat.factorization_eq_zero_of_not_dvd (hQuiet p hP hd)

theorem odd_length_quiet {q p k : ℕ} (hp : p.Prime) (hqp : p∣q+1) (he : Even k) :
    ¬p∣G q (k+1) := by
  obtain ⟨j,hj⟩ := even_iff_two_dvd.mp he
  have h2 : G q 2=q+1 := by simp [G,Finset.sum_range_succ,Nat.add_comm]
  have hF : p∣G q k := by
    rw [hj]
    exact period_funding (h2 ▸ hqp)
  intro hd
  rw [show k+1=1+k by omega,Gadd] at hd
  have hh := Nat.dvd_sub hd (dvd_mul_of_dvd_right hF (q^1))
  rw [Nat.add_sub_cancel] at hh
  exact hp.not_dvd_one (by simpa [G] using hh)

theorem append_balanced_parity {m q b : ℕ} (hm : 0<m) (hq : q.Prime) (hqm : ¬q∣m)
    (hR : ∀ p, p.Prime → p∣m → p∣q+1) (he : Even (b+v q (sig m))) :
    ∃ w : ℕ, 0<w ∧ Den w=Den m*q^b ∧ (∀ p, p.Prime → p∣w → p∣m ∨ p=q) :=
  quiet_with_carry hm hq hqm (fun p hp hd => odd_length_quiet hp (hR p hp hd) he)

theorem two_seeds_all_exponents {m M q : ℕ} (hm : 0<m) (hM : 0<M) (hq : q.Prime)
    (hqm : ¬q∣m) (hqM : ¬q∣M) (hD : Den M=Den m)
    (hR : ∀ p, p.Prime → p∣m → p∣q+1)
    (hR' : ∀ p, p.Prime → p∣M → p∣q+1)
    (hOpp : Even (v q (sig m)) ↔ Odd (v q (sig M))) (b : ℕ) :
    ∃ w : ℕ, 0<w ∧ Den w=Den m*q^b ∧ (∀ p, p.Prime → p∣w → p∣m ∨ p∣M ∨ p=q) := by
  by_cases h : Even (b+v q (sig m))
  · obtain ⟨w,hw,hD,hW⟩ := append_balanced_parity hm hq hqm hR h
    refine ⟨w,hw,hD,?_⟩
    intro p hp hd
    rcases hW p hp hd with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · have h' : Even (b+v q (sig M)) := by
      rw [Nat.even_iff] at h ⊢
      rw [Nat.even_iff,Nat.odd_iff] at hOpp
      omega
    obtain ⟨w,hw,hOut,hW⟩ := append_balanced_parity hM hq hqM hR' h'
    refine ⟨w,hw,hOut.trans (congrArg (·*q^b) hD),?_⟩
    exact fun p hp hd => Or.inr (hW p hp hd)

theorem paid_neutral_seed {m H : ℕ} (hm : 0<m) (hH : 0<H)
    (hHc : m.Coprime H) (hFund : H∣sig m) (hNeutral : m.Coprime (sig H)) :
    Den (m*H)=Den m := by
  have hW : 0<m*H := Nat.mul_pos hm hH
  apply Nat.eq_of_factorization_eq (den_pos hW).ne' (den_pos hm).ne'
  intro p
  change v p (Den (m*H))=v p (Den m)
  rw [den_v hW (sig_pos hW),den_v hm (sig_pos hm),sigmul hHc,
    v_mul hm hH,v_mul (sig_pos hm) (sig_pos hH)]
  by_cases hp : p.Prime
  · by_cases hd : p∣m
    · have h0 : v p H=0 := factorization_coprime_zero hp (hHc.coprime_dvd_left hd)
      have h1 : v p (sig H)=0 := factorization_coprime_zero hp (hNeutral.coprime_dvd_left hd)
      simp [h0,h1]
    · have h0 : v p m=0 := Nat.factorization_eq_zero_of_not_dvd hd
      have hb : v p H≤v p (sig m) :=
        (Nat.factorization_le_iff_dvd hH.ne' (sig_pos hm).ne').mpr hFund p
      omega
  · have hZ (n : ℕ) : v p n=0 := Nat.factorization_eq_zero_of_not_prime _ hp
    simp [hZ]

/-- A paid, old-neutral block supported on q+1 flips the q carry
parity and closes the entire q exponent fibre. -/
theorem paid_flip_all_exponents {m H q : ℕ} (hm : 0<m) (hH : 0<H) (hq : q.Prime)
    (hHc : m.Coprime H) (hFund : H∣sig m) (hNeutral : m.Coprime (sig H))
    (hR : ∀ p, p.Prime → p∣m → p∣q+1)
    (hV : ∀ p, p.Prime → p∣H → p∣q+1) (hFlip : Odd (v q (sig H))) (b : ℕ) :
    ∃ w : ℕ, 0<w ∧ Den w=Den m*q^b ∧ (∀ p, p.Prime → p∣w → p∣m ∨ p∣H ∨ p=q) := by
  have hNo : ¬q∣q+1 := by
    intro hd
    have hh := Nat.dvd_sub hd (dvd_refl q)
    have h1 : q+1-q=1 := by omega
    exact hq.not_dvd_one (h1 ▸ hh)
  have hqm : ¬q∣m := fun h => hNo (hR q hq h)
  have hqH : ¬q∣H := fun h => hNo (hV q hq h)
  have hqM : ¬q∣m*H := fun h => (hq.dvd_mul.mp h).elim hqm hqH
  have hM : 0<m*H := Nat.mul_pos hm hH
  have hOpp : Even (v q (sig m)) ↔ Odd (v q (sig (m*H))) := by
    rw [sigmul hHc,v_mul (sig_pos hm) (sig_pos hH),Nat.even_iff,Nat.odd_iff]
    rw [Nat.odd_iff] at hFlip
    omega
  obtain ⟨w,hw,hD,hW⟩ := two_seeds_all_exponents hm hM hq hqm hqM
    (paid_neutral_seed hm hH hHc hFund hNeutral) hR
    (fun p hp hd => (hp.dvd_mul.mp hd).elim (hR p hp) (hV p hp)) hOpp b
  refine ⟨w,hw,hD,?_⟩
  intro p hp hd
  rcases hW p hp hd with h|h|h
  · exact Or.inl h
  · rcases hp.dvd_mul.mp h with he|he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr h)

#print axioms two_seeds_all_exponents
#print axioms paid_flip_all_exponents

/-- A single fixed cancelable block yields the full q fibre across
an entire progression of old p exponents. -/
theorem all_b_from_block {p q H a b T : ℕ} (hp : p.Prime) (hq : q.Prime) (hH : 0<H)
    (hpq : p∣q+1) (hHc : p.Coprime H) (hNeutral : p.Coprime (sig H))
    (hV : ∀ r, r.Prime → r∣H → r∣q+1) (hFlip : Odd (v q (sig H)))
    (hReturn : H∣G p T) (ha : T ∣ a+1) :
    ∃ w : ℕ, 0<w ∧ Den w=p^a*q^b ∧
      (∀ r, r.Prime → r∣w → r=p ∨ r∣H ∨ r=q) := by
  let m := p^a
  have hm : 0<m := pow_pos hp.pos _
  have hOld : Den m=p^a := by
    change Den (p^a)=p^a
    unfold Den
    rw [gpow hp,den_of_coprime hm]
    exact (hp.coprime_iff_not_dvd.mpr (own_not_dvd hp.one_lt (by omega))).pow_left _
  have hR (r : ℕ) (hr : r.Prime) (hd : r∣m) : r=p :=
    (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)
  have hf : H∣sig m := by
    change H∣sig (p^a)
    rw [gpow hp]
    obtain ⟨K,hK⟩ := ha
    rw [hK]
    exact period_funding hReturn
  obtain ⟨w,hw,hD,hS⟩ := paid_flip_all_exponents hm hH hq (hHc.pow_left _)
    hf (hNeutral.pow_left _) (fun r hr hd => (hR r hr hd).symm ▸ hpq) hV hFlip b
  rw [hOld] at hD
  refine ⟨w,hw,hD,?_⟩
  intro r hr hd
  rcases hS r hr hd with h|h
  · exact Or.inl (hR r hr h)
  · exact Or.inr h

theorem binary_37_73_fibres {a b : ℕ} (ha : 256∣a+1) :
    ∃ w : ℕ, 0<w ∧ Den w=37^a*73^b ∧
      (∀ r, r.Prime → r∣w → r=37 ∨ r=2 ∨ r=73) := by
  have hSig : sig (2^8)=511 := by
    rw [gpow Nat.prime_two]
    decide
  have hN : (37:ℕ).Coprime (sig (2^8)) := by rw [hSig]; decide
  have hParity : Odd (v 73 (sig (2^8))) := by
    rw [hSig]
    have hp : Nat.Prime 73 := by decide
    have h1 : 1≤v 73 511 := (hp.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
    have h2 : ¬2≤v 73 511 := fun h => (by decide : ¬73^2∣511)
      ((hp.pow_dvd_iff_le_factorization (by decide)).mpr h)
    have hv : v 73 511=1 := by omega
    rw [hv]
    decide
  have hs : ∀ r : ℕ, r.Prime → r∣2^8 → r∣73+1 := by
    intro r hr hd
    have he := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd)
    subst r; decide
  have hReturn : 2^8∣G 37 256 :=
    G_prime_power_dvd (x:=37) (r:=2) (k:=8) (by decide) (by decide)
  obtain ⟨w,hw,hD,hW⟩ := all_b_from_block (H:=2^8) (q:=73) (p:=37) (a:=a) (b:=b)
    (by decide) (by decide) (by decide) (by decide) (by decide) hN hs hParity hReturn ha
  refine ⟨w,hw,hD,?_⟩
  intro r hr hd
  rcases hW r hr hd with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  · exact Or.inr (Or.inr h)

#print axioms all_b_from_block
#print axioms binary_37_73_fibres
end OppositeSeeds
