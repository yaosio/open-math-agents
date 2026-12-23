import RoughQuietSmallPrimes
import OppositeSeeds
namespace RoughPaidBlock
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 8000000

/-- Arbitrary fully funded, old-neutral helper blocks behave like one
coupon; their individual profiles can be combined without reintroducing
a denominator on any helper prime. -/
theorem paid_block {S:Finset ℕ} (hS:PrimeSet S) {u H:ℕ}
    (hu:0<u) (hH:0<H) (huH:u.Coprime H) (hPay:H∣sig u)
    (hNeutral:u.Coprime (sig H))
    (hOutside:∀p∈S,(u*H).Coprime p)
    (a e:ℕ→ℕ)
    (hE:∀p∈S,e p=a p+v p (sig u)+v p (sig H))
    (hQuiet:(sig (PowProd S e)).Coprime (BaseProd S))
    (hSafe:u.Coprime (sig (PowProd S e))) :
    0<u*H*PowProd S e ∧ Den (u*H*PowProd S e)=Den u*PowProd S a := by
  classical
  let m:=u*H
  let R:=PowProd S e
  have hm:0<m:=Nat.mul_pos hu hH
  have hR:0<R:=pow_prod_pos hS _
  have hD:Den m=Den u:=OppositeSeeds.paid_neutral_seed hu hH huH hPay hNeutral
  have hmR:m.Coprime R:=by
    unfold R PowProd
    exact Nat.Coprime.prod_right (fun p hp=>(hOutside p hp).pow_right _)
  have hw:0<m*R:=Nat.mul_pos hm hR
  refine ⟨hw,?_⟩
  apply Nat.eq_of_factorization_eq (den_pos hw).ne' (Nat.mul_pos (den_pos hu) (pow_prod_pos hS _)).ne'
  intro p
  change v p (Den (m*R))=v p (Den u*PowProd S a)
  rw [←hD,den_v hw (sig_pos hw),sigmul hmR,v_mul hm hR,
    v_mul (sig_pos hm) (sig_pos hR),v_mul (den_pos hm) (pow_prod_pos hS _),
    den_v hm (sig_pos hm),powprod_v hS,powprod_v hS]
  by_cases hp:p∈S
  · rw [if_pos hp,if_pos hp]
    have hVm:v p m=0:=factorization_coprime_zero (hS p hp) (hOutside p hp).symm
    have hSR:v p (sig R)=0:=factorization_coprime_zero (hS p hp) ((Nat.coprime_prod_right_iff.mp hQuiet) p hp).symm
    have hSm:v p (sig m)=v p (sig u)+v p (sig H):=by unfold m;rw [sigmul huH,v_mul (sig_pos hu) (sig_pos hH)]
    rw [hVm,hSR,hSm,hE p hp]
    omega
  · rw [if_neg hp,if_neg hp]
    by_cases hpos:0<v p (Den m)
    · have huPos:0<v p (Den u):=hD ▸ hpos
      have hpu:0<v p u:=by rw [den_v hu (sig_pos hu)] at huPos;omega
      have hPrime:p.Prime:=by by_contra h;exact hpu.ne' (Nat.factorization_eq_zero_of_not_prime _ h)
      have hpd:p∣u:=Nat.dvd_of_factorization_pos hpu.ne'
      have hSR:v p (sig R)=0:=factorization_coprime_zero hPrime (hSafe.coprime_dvd_left hpd)
      rw [hSR]
      omega
    · rw [den_v hm (sig_pos hm)] at hpos
      omega

#print axioms paid_block
end RoughPaidBlock
