import DenominatorGrid

namespace PhaseMask
open Phase19 RankCarry PeriodicAdjoin ChargePeriods BothParities DenominatorGrid
open scoped BigOperators

/-- With the new row length and its canceling shifts fixed, only net
old-prime balances matter. Incoming carries may migrate across rows. -/
theorem shifted_projection {q m M b j : ℕ} {c : ℕ → ℕ} (hq : q.Prime)
    (_hm : 0<m) (hM : 0<M) (hqm : ¬q∣m)
    (hMval : ∀ p, v p M = v p m+c p) (hc : ∀ p, v p m=0 → c p=0)
    (hPay : ∀ p, v p m≠0 → v p (G q (b+j+1))=c p) (p : ℕ) :
    v p (Den (M*q^(b+j))) =
      if p=q then b+j-v q (sig M) else v p m-v p (sig M) := by
  have hqpow : 0<q^(b+j) := pow_pos hq.pos _
  have hw : 0<M*q^(b+j) := Nat.mul_pos hM hqpow
  have h0 : v q m=0 := Nat.factorization_eq_zero_of_not_dvd hqm
  have h0M : v q M=0 := by rw [hMval,hc _ h0,h0]
  have hNo : ¬q∣M := by
    intro h
    have hh : 1≤v q M := (hq.dvd_iff_one_le_factorization hM.ne').mp h
    omega
  have hs : sig (M*q^(b+j))=sig M*G q (b+j+1) := by
    rw [sigmul ((hq.coprime_iff_not_dvd.mpr hNo).symm.pow_right _),gpow hq]
  have hG : 0<G q (b+j+1) := Gpos _ _ (by omega)
  rw [den_v hw (sig_pos hw),v_mul hM hqpow,v_qpow hq,hs,v_mul (sig_pos hM) hG,hMval]
  by_cases hp : p=q
  · subst p
    have hOwn : v q (G q (b+j+1))=0 := Nat.factorization_eq_zero_of_not_dvd
      (own_not_dvd hq.one_lt (by omega))
    simp [h0,hc _ h0,hOwn]
  · simp only [if_neg hp]
    by_cases hn : v p m=0
    · simp [hn,hc _ hn]
    · rw [hPay p hn]
      omega

theorem shifted_iff {q m M b j : ℕ} {c : ℕ → ℕ} (hq : q.Prime)
    (hm : 0<m) (hM : 0<M) (hqm : ¬q∣m) (hb : 0<b)
    (hMval : ∀ p, v p M = v p m+c p) (hc : ∀ p, v p m=0 → c p=0)
    (hPay : ∀ p, v p m≠0 → v p (G q (b+j+1))=c p) :
    Den (M*q^(b+j))=Den m*q^b ↔
      v q (sig M)=j ∧
      (∀ p, p≠q → v p m-v p (sig M)=v p m-v p (sig m)) := by
  have hProj := shifted_projection hq hm hM hqm hMval hc hPay
  have h0 : v q m=0 := Nat.factorization_eq_zero_of_not_dvd hqm
  have ht (p : ℕ) : v p (Den m*q^b) =
      v p m-v p (sig m)+(if p=q then b else 0) := by
    rw [v_mul (den_pos hm) (pow_pos hq.pos _),v_qpow hq,den_v hm (sig_pos hm)]
  constructor
  · intro H
    refine ⟨?_,?_⟩
    · have h := hProj q
      rw [H,ht,h0] at h
      simp at h
      omega
    · intro p hp
      have h := hProj p
      rw [H,ht] at h
      simpa only [if_neg hp,add_zero] using h.symm
  · rintro ⟨hQ,hOld⟩
    apply Nat.eq_of_factorization_eq (den_pos (Nat.mul_pos hM (pow_pos hq.pos _))).ne'
      (Nat.mul_pos (den_pos hm) (pow_pos hq.pos _)).ne'
    intro p
    change v p (Den (M*q^(b+j))) = v p (Den m*q^b)
    rw [hProj,ht]
    by_cases h : p=q
    · subst p; simp [hQ,h0]
    · simp [h,hOld p h]

/-- Exact periodicity of valuations truncated at a chosen threshold.
The threshold can be smaller than the actual valuation. -/
theorem capped_v_add {p F H K : ℕ} (hp : p.Prime) (hF : 0<F)
    (hH : p^K∣H) : min K (v p (F+H)) = min K (v p F) := by
  have hS : 0<F+H := by omega
  by_cases h : K ≤ v p F
  · have hD : p^K∣F := (hp.pow_dvd_iff_le_factorization hF.ne').mpr h
    have hE : K≤v p (F+H) := (hp.pow_dvd_iff_le_factorization hS.ne').mp (dvd_add hD hH)
    simp [Nat.min_eq_left h,Nat.min_eq_left hE]
  · have hlt : v p F+1≤K := by omega
    rw [v_add_divisible hp hF ((pow_dvd_pow p hlt).trans hH)]

theorem capped_row_add {r p A c K : ℕ} (hp : p.Prime) (hA : 0<A)
    (h : p^K∣G r c) : min K (v p (G r (A+c)))=min K (v p (G r A)) := by
  rw [Gadd]
  exact capped_v_add hp (Gpos _ _ hA) (dvd_mul_of_dvd_right h _)

#print axioms shifted_iff
#print axioms capped_row_add
end PhaseMask
