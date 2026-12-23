import AcyclicOrder
namespace CyclicBlockPruning
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 7000000

/-- A factor which has no remaining denominator and supplies no credit
to the retained factor is dispensable, even if its own rows contain
arbitrary powered cycles. -/
theorem remove_sink {m H:ℕ} (hm:0<m) (hH:0<H)
    (hMH:m.Coprime H) (hNo:m.Coprime (sig H))
    (hAux:H.Coprime (Den (m*H))) :
    Den (m*H)=Den m := by
  have hW:0<m*H:=Nat.mul_pos hm hH
  apply Nat.eq_of_factorization_eq (den_pos hW).ne' (den_pos hm).ne'
  intro p
  change v p (Den (m*H))=v p (Den m)
  by_cases hp:p.Prime
  · by_cases hpm:p∣m
    · rw [den_v hW (sig_pos hW),sigmul hMH,v_mul hm hH,
        v_mul (sig_pos hm) (sig_pos hH),den_v hm (sig_pos hm)]
      have h0:v p H=0:=factorization_coprime_zero hp (hMH.coprime_dvd_left hpm)
      have h1:v p (sig H)=0:=factorization_coprime_zero hp (hNo.coprime_dvd_left hpm)
      simp [h0,h1]
    · by_cases hpH:p∣H
      · have h0:v p (Den (m*H))=0:=factorization_coprime_zero hp (hAux.coprime_dvd_left hpH)
        have hm0:v p m=0:=Nat.factorization_eq_zero_of_not_dvd hpm
        rw [h0,den_v hm (sig_pos hm),hm0]
        simp
      · have hm0:v p m=0:=Nat.factorization_eq_zero_of_not_dvd hpm
        have hH0:v p H=0:=Nat.factorization_eq_zero_of_not_dvd hpH
        rw [den_v hW (sig_pos hW),v_mul hm hH,den_v hm (sig_pos hm),hm0,hH0]
        simp
  · have hzero (x:ℕ):v p x=0:=Nat.factorization_eq_zero_of_not_prime _ hp
    simp [hzero]

/-- A source block having no target prime must have integral abundancy:
without incoming credit it pays all of its own denominator debt. -/
theorem source_multiperfect {m H:ℕ} (hm:0<m) (hH:0<H)
    (hMH:m.Coprime H) (hNo:H.Coprime (sig m))
    (hAux:H.Coprime (Den (m*H))):Den H=1 := by
  have hW:0<m*H:=Nat.mul_pos hm hH
  apply Nat.eq_of_factorization_eq (den_pos hH).ne' (by decide : (1:ℕ)≠0)
  intro p
  change v p (Den H)=v p 1
  by_cases hp:p.Prime
  · by_cases hpH:p∣H
    · have h0:v p (Den (m*H))=0:=factorization_coprime_zero hp (hAux.coprime_dvd_left hpH)
      have h1:v p m=0:=factorization_coprime_zero hp (hMH.symm.coprime_dvd_left hpH)
      have h2:v p (sig m)=0:=factorization_coprime_zero hp (hNo.coprime_dvd_left hpH)
      rw [den_v hW (sig_pos hW),sigmul hMH,v_mul hm hH,
        v_mul (sig_pos hm) (sig_pos hH),h1,h2] at h0
      rw [den_v hH (sig_pos hH)]
      simp [v] at h0 ⊢
      exact h0
    · have hH0:v p H=0:=Nat.factorization_eq_zero_of_not_dvd hpH
      rw [den_v hH (sig_pos hH),hH0]
      simp [v]
  · have hzero (x:ℕ):v p x=0:=Nat.factorization_eq_zero_of_not_prime _ hp
    simp [hzero]

/-- A least witness cannot have a nontrivial dispensable block. -/
theorem minimal_no_sink {m H n:ℕ} (hm:0<m) (hH:1<H)
    (hMH:m.Coprime H) (hNo:m.Coprime (sig H))
    (hAux:H.Coprime n) (hD:Den (m*H)=n)
    (hMin:∀w:ℕ,0<w→Den w=n→m*H≤w):False := by
  have hDen:=remove_sink hm (by omega) hMH hNo (hD.symm ▸ hAux)
  have h:=hMin m hm (hDen.symm.trans hD)
  have hh:=Nat.mul_lt_mul_of_pos_left hH hm
  omega

#print axioms remove_sink
#print axioms source_multiperfect
#print axioms minimal_no_sink
end CyclicBlockPruning
