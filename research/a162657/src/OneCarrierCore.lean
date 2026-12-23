import OneCarrierWindow
import PowerBank
namespace OneCarrierCore
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 7000000

/-- Direct explicit witness: one funded prime power and a receiver row product.
The old denominator need not contain every prime in the old witness. -/
theorem funded_product {Q : Finset ℕ} (hQ : PrimeSet Q) {m r c:ℕ}
    (hm:0<m) (hr:r.Prime) (hrQ:r∉Q) (hmr:m.Coprime r)
    (hmQ:∀p∈Q,m.Coprime p) (hPay:r^c∣sig m) (a e:ℕ→ℕ)
    (hE:∀p∈Q,e p=a p+v p (sig m)+v p (sig (r^c)))
    (hOld:∀p, (0<v p (Den m))→v p (sig (r^c))=0)
    (hQuiet:∀p, (p∈Q ∨ 0<v p (Den m))→v p (sig (PowProd Q e))=0) :
    0<m*r^c*PowProd Q e ∧ Den (m*r^c*PowProd Q e)=Den m*PowProd Q a:=by
  classical
  let H:=r^c
  let R:=PowProd Q e
  let W:=m*H*R
  have hH:0<H:=pow_pos hr.pos _
  have hR:0<R:=pow_prod_pos hQ _
  have hW:0<W:=Nat.mul_pos (Nat.mul_pos hm hH) hR
  have hmH:m.Coprime H:=hmr.pow_right _
  have hmR:m.Coprime R:=by
    unfold R PowProd
    exact Nat.Coprime.prod_right (fun p hp=>(hmQ p hp).pow_right _)
  have hHR:H.Coprime R:=by
    unfold H R PowProd
    apply Nat.Coprime.prod_right
    intro p hp
    exact (((Nat.coprime_primes hr (hQ p hp)).mpr (fun h=>hrQ (h.symm ▸ hp))).pow_left _).pow_right _
  have hSigW:sig W=sig m*sig H*sig R:=by unfold W;rw [sigmul (hmR.mul_left hHR),sigmul hmH]
  have hDenQ:0<Den m*PowProd Q a:=Nat.mul_pos (den_pos hm) (pow_prod_pos hQ _)
  refine ⟨hW,?_⟩
  apply Nat.eq_of_factorization_eq (den_pos hW).ne' hDenQ.ne'
  intro p
  change v p (Den W)=v p (Den m*PowProd Q a)
  change v p (((sig W:ℚ)/(W:ℚ)).den)=v p (Den m*PowProd Q a)
  rw [den_v hW (sig_pos hW),v_mul (den_pos hm) (pow_prod_pos hQ _) p]
  have hD:v p (Den m)=v p m-v p (sig m):=den_v hm (sig_pos hm) p
  rw [hD,powprod_v hQ,hSigW,v_mul (Nat.mul_pos (sig_pos hm) (sig_pos hH)) (sig_pos hR),v_mul (sig_pos hm) (sig_pos hH)]
  change v p (m*H*R) - _ = _
  rw [v_mul (Nat.mul_pos hm hH) hR,v_mul hm hH]
  unfold H R
  rw [v_qpow hr,powprod_v hQ]
  by_cases hp:p∈Q
  · have hne:p≠r:=fun h=>hrQ (h ▸ hp)
    have hVm:v p m=0:=factorization_coprime_zero (hQ p hp) (hmQ p hp).symm
    simp only [if_pos hp,if_neg hne]
    rw [hVm,hE p hp,hQuiet p (Or.inl hp)]
    omega
  · simp only [if_neg hp]
    by_cases he:p=r
    · subst p
      have hVm:v r m=0:=factorization_coprime_zero hr hmr.symm
      have hfund:c≤v r (sig m):=(hr.pow_dvd_iff_le_factorization (sig_pos hm).ne').mp hPay
      rw [if_pos rfl,hVm]
      omega
    · rw [if_neg he]
      by_cases hPos:0<v p (Den m)
      · rw [hOld p hPos,hQuiet p (Or.inr hPos)]
        omega
      · have hz:v p m≤v p (sig m):=by rw [hD] at hPos;omega
        omega

#print axioms funded_product
end OneCarrierCore
