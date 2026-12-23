import OneCarrierCore
import SquarefreeMixedProfile
namespace LocalDenominatorControl
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 10000000

/-- For any prescribed finite local denominator vector and existing
coprime seed u, one large prime q in a reduced arithmetic progression
gives exactly the desired valuations on the protected primes.
The receiver product has bounded multiplicative overhead over σ(u),
uniform in u; q itself occurs to exponent one in the denominator.
Other denominator primes are not controlled here. -/
theorem local_profile {S:Finset ℕ} (hS:PrimeSet S) {u:ℕ} (hu:0<u)
    (huS:∀p∈S,u.Coprime p) (a:ℕ→ℕ):
    ∃ e j:ℕ→ℕ,∃N z C:ℕ,0<N ∧ z.Coprime N ∧
      N=PowProd S (fun p=>j p+1) ∧
      (∀p∈S,0<j p ∧ j p≤S.card.factorial ∧ e p=a p+v p (sig u)+j p) ∧
      PowProd S e≤PowProd S (fun p=>a p+S.card.factorial)*sig u ∧
      C=max (max u (sig u)) (max (S.sup id) (sig (PowProd S e))) ∧
      ∀q:ℕ,q.Prime→C<q→ q ≡ z [MOD N]→
        0<u*q*PowProd S e ∧
        (∀p∈S,v p (Den (u*q*PowProd S e))=a p) ∧
        v q (Den (u*q*PowProd S e))=1 := by
  classical
  let x:=fun p=>a p+v p (sig u)
  have hex:∀p:ℕ,∃j:ℕ,p∈S→0<j ∧ j≤S.card.factorial ∧ QuietAt S p (x p+j+1):=by
    intro p
    by_cases hp:p∈S
    · obtain ⟨j,hj,hcap,hquiet⟩:=OneCarrierWindow.quiet_window hS hp (x p)
      exact ⟨j,fun _=>⟨hj,hcap,hquiet⟩⟩
    · exact ⟨0,fun h=>False.elim (hp h)⟩
  choose j hj using hex
  let e:=fun p=>x p+j p
  let R:=PowProd S e
  have hR:0<R:=pow_prod_pos hS _
  let N:=PowProd S (fun p=>j p+1)
  obtain ⟨z,hz,hZ⟩:=SquarefreeMixedProfile.mixed_crt hS j
  let C:=max (max u (sig u)) (max (S.sup id) (sig R))
  have hQuiet:(sig R).Coprime (BaseProd S):=by
    unfold R
    rw [sigma_product hS]
    exact Nat.Coprime.prod_left (fun p hp=>(hj p hp).2.2)
  have hRD:PowProd S (fun p=>v p (sig u))∣sig u:=by
    apply (Nat.factorization_le_iff_dvd (pow_prod_pos hS _).ne' (sig_pos hu).ne').mp
    intro p
    change v p (PowProd S (fun p=>v p (sig u)))≤v p (sig u)
    rw [powprod_v hS]
    split <;> omega
  have hRbound:R≤PowProd S (fun p=>a p+S.card.factorial)*sig u:=by
    calc
      R ≤ PowProd S (fun p=>a p+S.card.factorial+v p (sig u)):=by
        unfold R PowProd
        apply prod_le_prod'
        intro p hp
        apply Nat.pow_le_pow_right (hS p hp).pos
        have hh:=(hj p hp).2.1
        dsimp [e,x]
        omega
      _ = PowProd S (fun p=>a p+S.card.factorial)*PowProd S (fun p=>v p (sig u)):=by
        unfold PowProd
        simp only [pow_add,prod_mul_distrib]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (sig_pos hu) hRD)
  refine ⟨e,j,N,z,C,pow_prod_pos hS _,hz,rfl,fun p hp=>⟨(hj p hp).1,(hj p hp).2.1,rfl⟩,hRbound,rfl,?_⟩
  intro q hq hqC hqZ
  have hqS:q∉S:=fun h=>Nat.not_le_of_gt hqC ((le_sup (f:=id) h).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hqU:u<q:=((le_max_left _ _).trans (le_max_left _ _)).trans_lt hqC
  have hqSU:sig u<q:=((le_max_right _ _).trans (le_max_left _ _)).trans_lt hqC
  have hqSR:sig R<q:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt hqC
  have huq:u.Coprime q:=(hq.coprime_iff_not_dvd.mpr (fun h=>Nat.not_le_of_gt hqU (Nat.le_of_dvd hu h))).symm
  have huR:u.Coprime R:=by
    unfold R PowProd
    exact Nat.Coprime.prod_right (fun p hp=>(huS p hp).pow_right _)
  have hqR:q.Coprime R:=by
    unfold R PowProd
    exact Nat.Coprime.prod_right (fun p hp=>((Nat.coprime_primes hq (hS p hp)).mpr (fun h=>hqS (h.symm ▸ hp))).pow_right _)
  let m:=u*q*R
  have hm:0<m:=Nat.mul_pos (Nat.mul_pos hu hq.pos) hR
  have hSig:sig m=sig u*sig q*sig R:=by unfold m;rw [sigmul (huR.mul_left hqR),sigmul huq]
  have hJ:∀p∈S,v p (sig q)=j p:=by
    intro p hp
    rw [sigprime hq]
    exact SquarefreeMixedProfile.exact_mixed (hS p hp) (fun h=>False.elim (by have hh:=(hj p hp).1;omega))
      ((hqZ.of_dvd (dvd_prod_of_mem _ hp)).trans (hZ p hp))
  have hDen (p:ℕ):v p (Den m)=v p m-v p (sig m):=den_v hm (sig_pos hm) p
  refine ⟨hm,?_,?_⟩
  · intro p hp
    change v p (Den m)=a p
    have hpu:v p u=0:=factorization_coprime_zero (hS p hp) (huS p hp).symm
    have hpq:p≠q:=fun h=>hqS (h ▸ hp)
    have hpq0:v p q=0:=factorization_coprime_zero (hS p hp) ((Nat.coprime_primes (hS p hp) hq).mpr hpq)
    have hpR:v p R=e p:=by unfold R;rw [powprod_v hS,if_pos hp]
    have hS0:v p (sig R)=0:=factorization_coprime_zero (hS p hp) ((Nat.coprime_prod_right_iff.mp hQuiet) p hp).symm
    rw [hDen,hSig,v_mul (Nat.mul_pos (sig_pos hu) (sig_pos hq.pos)) (sig_pos hR),v_mul (sig_pos hu) (sig_pos hq.pos)]
    unfold m
    rw [v_mul (Nat.mul_pos hu hq.pos) hR,v_mul hu hq.pos,hpu,hpq0,hpR,hS0,hJ p hp]
    unfold e x
    omega
  · change v q (Den m)=1
    have hqu:v q u=0:=factorization_coprime_zero hq huq.symm
    have hqq:v q q=1:=hq.factorization_self
    have hqR0:v q R=0:=by unfold R;rw [powprod_v hS,if_neg hqS]
    have hqSu:v q (sig u)=0:=Nat.factorization_eq_zero_of_not_dvd (fun h=>Nat.not_le_of_gt hqSU (Nat.le_of_dvd (sig_pos hu) h))
    have hqSq:v q (sig q)=0:=by
      rw [sigprime hq]
      exact Nat.factorization_eq_zero_of_not_dvd (fun h=>hq.not_dvd_one (by have hh:=Nat.dvd_sub h (dvd_refl q);simpa using hh))
    have hqSr:v q (sig R)=0:=Nat.factorization_eq_zero_of_not_dvd (fun h=>Nat.not_le_of_gt hqSR (Nat.le_of_dvd (sig_pos hR) h))
    rw [hDen,hSig,v_mul (Nat.mul_pos (sig_pos hu) (sig_pos hq.pos)) (sig_pos hR),v_mul (sig_pos hu) (sig_pos hq.pos)]
    unfold m
    rw [v_mul (Nat.mul_pos hu hq.pos) hR,v_mul hu hq.pos,hqu,hqq,hqR0,hqSu,hqSq,hqSr]

#print axioms local_profile
end LocalDenominatorControl
