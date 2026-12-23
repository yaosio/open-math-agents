import PoweredDescendantExamples
namespace SquarefreeClosureObstruction
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 8000000

/-- Certificate for absence of receiver credit in any paid odd
squarefree bank, using a finite set closed under odd prime factors
of each member's successor. This is a specialization of the earlier
squarefree forest reachability theory, for concrete negative controls. -/
theorem no_charge {p F R:ℕ} (hF:0<F) (hR:0<R) (hOdd:R.Coprime 2) (hSq:Squarefree R)
    (hPay:Den R∣F) (W:Finset ℕ)
    (hRoot:∀r:ℕ,r.Prime → r≠2 → (r∣F) → r∈W)
    (hClosed:∀s∈W,∀r:ℕ,r.Prime → r≠2 → (r∣s+1) → r∈W)
    (hNo:∀s∈W,¬p∣s+1):v p (sig R)=0:=by
  classical
  let V:=R.primeFactors
  have hV(r:ℕ)(hr:r∈V):r.Prime∧r∣R∧r≠2:=by
    obtain ⟨hP,hD,_⟩:=Nat.mem_primeFactors.mp hr
    have h2:r≠2:=fun h=>(Nat.prime_two.coprime_iff_not_dvd.mp hOdd.symm) (h ▸ hD)
    exact ⟨hP,hD,h2⟩
  have hProd:(∏r∈V,r)=R:=by
    calc
      _ = ∏r∈V,r^(R.factorization r) := by
        apply Finset.prod_congr rfl
        intro r hr
        have hl:0<R.factorization r:=(hV r hr).1.factorization_pos_of_dvd hR.ne' (hV r hr).2.1
        have hh:R.factorization r≤1:=(Nat.squarefree_iff_factorization_le_one hR.ne').mp hSq r
        rw [show R.factorization r=1 by omega,pow_one]
      _ = R := (Nat.prod_primeFactors_pow_factorization hR.ne').symm
  have hSig:sig R=∏r∈V,(r+1):=by
    rw [←hProd,ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
    · exact Finset.prod_congr rfl (fun r hr=>sigprime (hV r hr).1)
    · intro r hr s hs hne
      exact (Nat.coprime_primes (hV r hr).1 (hV s hs).1).mpr hne
  have hAll:V⊆W:=by
    by_contra hn
    have hZ:(V \ W).Nonempty:=by
      by_contra h
      apply hn
      intro r hr
      by_contra hrw
      exact h ⟨r,Finset.mem_sdiff.mpr ⟨hr,hrw⟩⟩
    let r:=(V \ W).max' hZ
    have hr:(r∈V \ W):=Finset.max'_mem _ _
    obtain ⟨hrV,hrW⟩:=Finset.mem_sdiff.mp hr
    obtain ⟨hrP,hrD,hr2⟩:=hV r hrV
    have hrF:¬r∣F:=fun hh=>hrW (hRoot r hrP hr2 hh)
    have hrPay:R∣F*sig R:=(ResidualPoweredCoupon.paid_iff hR hF).mp hPay
    have hrS:r∣sig R:=(hrP.dvd_mul.mp (hrD.trans hrPay)).resolve_left hrF
    have hs:∃s∈V,r∣s+1:=by
      by_contra! hs
      have hz:(sig R).factorization r=0:=by
        rw [hSig,Nat.factorization_prod_apply (fun s _=>Nat.succ_ne_zero s)]
        exact Finset.sum_eq_zero (fun s hsV=>Nat.factorization_eq_zero_of_not_dvd (hs s hsV))
      exact (hrP.factorization_pos_of_dvd (sig_pos hR).ne' hrS).ne' hz
    obtain ⟨s,hsV,hsD⟩:=hs
    obtain ⟨hsP,_,hs2⟩:=hV s hsV
    have he:2∣s+1:=by
      have ho:=Nat.odd_iff.mp (hsP.odd_of_ne_two hs2)
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hc:(2:ℕ).Coprime r:=(Nat.coprime_primes Nat.prime_two hrP).mpr hr2.symm
    have hB:=Nat.le_of_dvd (Nat.succ_pos s) (hc.mul_dvd_of_dvd_of_dvd he hsD)
    have hlt:r<s:=by have h:=hrP.two_le;omega
    have hsW:s∈W:=by
      by_contra hn
      have hmem:s∈V \ W:=Finset.mem_sdiff.mpr ⟨hsV,hn⟩
      have hle:s≤r:=Finset.le_max' _ _ hmem
      omega
    exact hrW (hClosed s hsW r hrP hr2 hsD)
  rw [hSig]
  unfold v
  rw [Nat.factorization_prod_apply (fun r _=>Nat.succ_ne_zero r)]
  exact Finset.sum_eq_zero (fun r hr=>Nat.factorization_eq_zero_of_not_dvd (hNo r (hAll hr)))
#print axioms no_charge
end SquarefreeClosureObstruction
