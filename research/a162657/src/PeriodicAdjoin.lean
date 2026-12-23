import RankCarry

namespace PeriodicAdjoin
open Phase19 ChargeArithmetic RankCarry
open scoped BigOperators
abbrev v (p n : ℕ) : ℕ := n.factorization p

theorem sig_pos {m : ℕ} (hm : 0<m) : 0<sig m := by
  have hmem : m∈m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,Nat.ne_of_gt hm⟩
  rw [ArithmeticFunction.sigma_one_apply]
  exact lt_of_lt_of_le hm (Finset.single_le_sum (fun d _=>Nat.zero_le d) hmem)

theorem den_gcd {m U : ℕ} (hm : 0<m) :
    ((U:ℚ)/(m:ℚ)).den = m/m.gcd U := by
  let g := m.gcd U
  let N := m/g
  let V := U/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hm
  have hm' : g*N=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m U)
  have hu' : g*V=U := Nat.mul_div_cancel' (Nat.gcd_dvd_right m U)
  have hN : 0<N := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,mul_zero] at hm'
    exact (Nat.ne_of_gt hm) hm'.symm
  have hcast : (g:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
  have heq : ((U:ℚ)/(m:ℚ))=(V:ℚ)/(N:ℚ) := by
    have h1 : (g:ℚ)*(N:ℚ)=(m:ℚ) := by exact_mod_cast hm'
    have h2 : (g:ℚ)*(V:ℚ)=(U:ℚ) := by exact_mod_cast hu'
    rw [←h1,←h2,mul_div_mul_left _ _ hcast]
  rw [heq,den_of_coprime hN (Nat.coprime_div_gcd_div_gcd hg)]

theorem den_pos {m U : ℕ} (hm : 0<m) : 0<((U:ℚ)/(m:ℚ)).den := by
  rw [den_gcd hm]
  exact Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hm)

theorem den_v {m U : ℕ} (hm : 0<m) (hU : 0<U) (p : ℕ) :
    v p (((U:ℚ)/(m:ℚ)).den) = v p m - v p U := by
  unfold v
  rw [den_gcd hm,Nat.factorization_div (Nat.gcd_dvd_left m U),
    Nat.factorization_gcd hm.ne' hU.ne']
  change m.factorization p - min (m.factorization p) (U.factorization p) = _
  omega

theorem v_mul {A B : ℕ} (hA : 0<A) (hB : 0<B) (p : ℕ) :
    v p (A*B)=v p A+v p B := by
  unfold v
  rw [Nat.factorization_mul hA.ne' hB.ne',Finsupp.add_apply]

theorem v_qpow {q b p : ℕ} (hq : q.Prime) :
    v p (q^b) = if p=q then b else 0 := by
  unfold v
  rw [Nat.factorization_pow,hq.factorization,Finsupp.smul_apply,Finsupp.single_apply]
  by_cases h : p=q
  · subst p; simp
  · simp [h,Ne.symm h]

/-- Appending a new row can increase the old row exponents by exactly
what it cancels, while the old rows keep all their relevant charges. -/
theorem rebalanced_support {q m M b : ℕ} {c : ℕ → ℕ} (hq : q.Prime)
    (hm : 0<m) (hM : 0<M) (hqm : ¬q∣m)
    (hMval : ∀ p, v p M = v p m+c p) (hc : ∀ p, v p m=0 → c p=0)
    (hSame : ∀ p, p=q ∨ v p m≠0 → v p (sig M)=v p (sig m))
    (hPay : ∀ p, v p m≠0 → v p (G q (b+v q (sig m)+1))=c p) :
    ∃ w : ℕ, 0<w ∧ ((sig w:ℚ)/(w:ℚ)).den = ((sig m:ℚ)/(m:ℚ)).den*q^b ∧
      (∀ p : ℕ, p.Prime → p∣w → p∣m ∨ p=q) := by
  let j := v q (sig m)
  let x := b+j
  let w := M*q^x
  have hqpow : 0<q^x := pow_pos hq.pos _
  have hw : 0<w := Nat.mul_pos hM hqpow
  have h0 : v q m=0 := Nat.factorization_eq_zero_of_not_dvd hqm
  have h0M : v q M=0 := by rw [hMval,hc _ h0,h0]
  have hNo : ¬q∣M := by
    intro h
    have hh := (hq.dvd_iff_one_le_factorization hM.ne').mp h
    change v q M ≥ 1 at hh
    omega
  have hs : sig w=sig M*G q (x+1) := by
    unfold w
    rw [sigmul ((hq.coprime_iff_not_dvd.mpr hNo).symm.pow_right _),gpow hq]
  have hG : 0<G q (x+1) := Gpos _ _ (by omega)
  refine ⟨w,hw,?_,?_⟩
  swap
  · intro p hp hd
    by_cases he : p=q
    · exact Or.inr he
    · refine Or.inl ?_
      by_contra hh
      have h0p : v p m=0 := Nat.factorization_eq_zero_of_not_dvd hh
      have h1p : 1≤v p w := (hp.dvd_iff_one_le_factorization hw.ne').mp hd
      change 1≤v p (M*q^x) at h1p
      rw [v_mul hM hqpow,v_qpow hq,if_neg he,hMval,hc _ h0p,h0p] at h1p
      omega
  apply Nat.eq_of_factorization_eq (den_pos hw).ne'
    (Nat.mul_pos (den_pos hm) (pow_pos hq.pos _)).ne'
  intro p
  change v p (((sig w:ℚ)/(w:ℚ)).den) = v p (((sig m:ℚ)/(m:ℚ)).den*q^b)
  rw [den_v hw (sig_pos hw),v_mul (den_pos hm) (pow_pos hq.pos _) p,
    den_v hm (sig_pos hm),v_qpow hq,hs,v_mul (sig_pos hM) hG]
  unfold w
  rw [v_mul hM hqpow,v_qpow hq,hMval]
  by_cases hp : p=q
  · subst p
    have hOwn : v q (G q (x+1))=0 := Nat.factorization_eq_zero_of_not_dvd
      (own_not_dvd hq.one_lt (by omega))
    rw [hc _ h0,h0,hSame q (Or.inl rfl),hOwn]
    simp only [↓reduceIte]
    change 0+0+(b+j)-(j+0) = 0-j+b
    omega
  · simp only [if_neg hp]
    by_cases hn : v p m=0
    · rw [hc _ hn,hn]; simp
    · rw [hSame p (Or.inr hn)]
      have hEq : v p (G q (x+1))=c p := hPay p hn
      rw [hEq]
      omega

#print axioms rebalanced_support
end PeriodicAdjoin
