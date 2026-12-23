import CanonicalCoreArithmetic
namespace CanonicalPairObstruction
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset CanonicalGateBound
set_option maxHeartbeats 5000000
/-- The actual geometric row charges meet the abstract classification,
so every one-unit repair has one of just three (or four) target cores. -/
theorem canonical {p q d e x y j k:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hp2:p≠2) (hq2:q≠2) (hd:2≤d) (he:3≤e)
    (hBack:∀l,p∣G q l↔d∣l) (hFor:∀l,q∣G p l↔e∣l)
    (hC:v p (G q d)=1) (hD:v q (G p e)=1) (hJ:j+k≤1)
    (hx:x=e-2+v p (G q (y+1))+j) (hy:y=d-1+v q (G p (x+1))+k):
    (j=1 ∧ k=0 ∧ ((x=e∧y=d-1) ∨ (x=e-1∧y=d))) ∨
    (j=0 ∧ k=1 ∧ ((x=e-2∧y=d) ∨ (d=2∧x=e-1∧y=d+1))) :=by
  apply classify_linear hd he hJ hx hy
    (gate_linear hp hp2 hq.one_lt (by omega) (by omega) hBack hC)
    (gate_linear hq hq2 hp.one_lt (by omega) (by omega) hFor hD)
  · intro h;rw [h,hC]
  · intro h;rw [h];exact Nat.factorization_eq_zero_of_not_dvd (fun hh=>
      (Nat.not_dvd_of_pos_of_lt (by decide :0<1) (by omega :1<d)) (by simpa using Nat.dvd_sub ((hBack _).mp hh) (dvd_refl d)))
  · intro h;rw [h]
    by_cases hd2:d=2
    · rw [if_pos hd2]
      have heq:d+2=d*2:=by omega
      have hh:=UniformOddTowerSize.carry_active hp hp2 hq.one_lt (by omega :0<d) (by omega :0<d+2) ((hBack d).mpr (dvd_refl _)) (by rw [heq];exact dvd_mul_right _ _)
      rw [hC,heq,Nat.mul_div_cancel_left 2 (by omega :0<d)] at hh
      have hz:v p 2=0:=Nat.factorization_eq_zero_of_not_dvd (fun hd=>hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
      rw [heq,hh,hz,add_zero]
    · rw [if_neg hd2]
      exact Nat.factorization_eq_zero_of_not_dvd (fun hh=>
        (Nat.not_dvd_of_pos_of_lt (by decide :0<2) (by omega :2<d)) (by simpa using Nat.dvd_sub ((hBack _).mp hh) (dvd_refl d)))
  · intro h;rw [h];exact Nat.factorization_eq_zero_of_not_dvd (fun hh=>(Nat.not_dvd_of_pos_of_lt (by omega :0<e-1) (by omega :e-1<e)) ((hFor _).mp hh))
  · intro h;rw [h,hD]
  · intro h;rw [h];exact Nat.factorization_eq_zero_of_not_dvd (fun hh=>
      (Nat.not_dvd_of_pos_of_lt (by decide :0<1) (by omega :1<e)) (by simpa using Nat.dvd_sub ((hFor _).mp hh) (dvd_refl e)))
  · intro h;rw [h];exact Nat.factorization_eq_zero_of_not_dvd (fun hh=>
      (Nat.not_dvd_of_pos_of_lt (by decide :0<2) (by omega :2<e)) (by simpa using Nat.dvd_sub ((hFor _).mp hh) (dvd_refl e)))
#print axioms canonical
end CanonicalPairObstruction
