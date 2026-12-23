import ProtectedPrimeAdjoin
namespace TwoWitnessAdjunction
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 6000000

/-- Exact adjunction with a compensated preexisting charge on the new prime.
The old denominator, not the entire witness support, has to be protected. -/
theorem append {m q b:ℕ} (hm:0<m) (hq:q.Prime) (hmq:m.Coprime q)
    (hQuiet:∀p,0<v p (Den m)→v p (sig (q^(b+v q (sig m))))=0) :
    Den (m*q^(b+v q (sig m)))=Den m*q^b := by
  let x:=b+v q (sig m)
  have hB:0<q^x:=pow_pos hq.pos _
  have hE:0<q^b:=pow_pos hq.pos _
  have hM:0<m*q^x:=Nat.mul_pos hm hB
  have hD:0<Den m*q^b:=Nat.mul_pos (den_pos hm) hE
  apply Nat.eq_of_factorization_eq (den_pos hM).ne' hD.ne'
  intro p
  change v p (Den (m*q^x))=v p (Den m*q^b)
  rw [den_v hM (sig_pos hM),sigmul (hmq.pow_right _),v_mul hm hB,
    v_mul (sig_pos hm) (sig_pos hB),v_mul (den_pos hm) hE,den_v hm (sig_pos hm),
    v_qpow hq,v_qpow hq]
  by_cases hp:p=q
  · subst p
    have hz:v q m=0:=factorization_coprime_zero hq hmq.symm
    have hv:v q (sig (q^x))=0:=by
      rw [gpow hq]
      exact Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hq.one_lt (by omega))
    simp [hz,hv,x]
  · simp only [hp,if_false,add_zero]
    by_cases hh:0<v p (Den m)
    · rw [hQuiet p hh,add_zero]
    · rw [den_v hm (sig_pos hm)] at hh
      omega

/-- Two different witnesses of one denominator can act as a steering
pair. If the gate of every old denominator prime is a multiple of d,
and the new-prime charges differ modulo d, all new exponents are attained. -/
theorem all_powers {q n m0 m1 d:ℕ} (hq:q.Prime)
    (h0:0<m0) (h1:0<m1) (hC0:m0.Coprime q) (hC1:m1.Coprime q)
    (hD0:Den m0=n) (hD1:Den m1=n)
    (hOrder:v q (sig m0)≤v q (sig m1))
    (hGap:¬d∣v q (sig m1)-v q (sig m0))
    (hQuiet:∀l,¬d∣l→∀r,0<v r n→v r (G q l)=0) :
    ∀b:ℕ,∃m:ℕ,0<m∧Den m=n*q^b:=by
  intro b
  let c0:=v q (sig m0)
  let c1:=v q (sig m1)
  have hAlt:¬(d∣b+c0+1 ∧ d∣b+c1+1):=by
    rintro ⟨hd0,hd1⟩
    have hSub:=Nat.dvd_sub hd1 hd0
    have hEq:b+c1+1-(b+c0+1)=c1-c0:=by omega
    rw [hEq] at hSub
    exact hGap hSub
  by_cases h:d∣b+c0+1
  · have hAct:¬d∣b+c1+1:=fun hh=>hAlt ⟨h,hh⟩
    refine ⟨m1*q^(b+c1),Nat.mul_pos h1 (pow_pos hq.pos _),?_⟩
    rw [←hD1]
    apply append h1 hq hC1
    intro r hr
    rw [gpow hq]
    exact hQuiet _ hAct r (by simpa [hD1] using hr)
  · refine ⟨m0*q^(b+c0),Nat.mul_pos h0 (pow_pos hq.pos _),?_⟩
    rw [←hD0]
    apply append h0 hq hC0
    intro r hr
    rw [gpow hq]
    exact hQuiet _ h r (by simpa [hD0] using hr)

#print axioms append
#print axioms all_powers
end TwoWitnessAdjunction
