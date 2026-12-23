import RoughGateGap
namespace ProbabilisticDescending
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 8000000

/-- With no auxiliary primes, the descending recurrence exists for
every vector of external credits. Its only remaining constraint is
the absence of upward leakage. -/
theorem choose (S:Finset ℕ) (b:ℕ→ℕ):
    ∃e:ℕ→ℕ,∀p∈S,e p=b p+∑q∈S.filter (fun q=>p<q),v p (G q (e q+1)) := by
  classical
  induction S using Finset.induction_on_max generalizing b with
  | empty=>exact ⟨fun _=>0,by simp⟩
  | insert p S hmax ih=>
    have hpS:p∉S:=fun h=>lt_irrefl p (hmax p h)
    let E:=b p
    let F:=G p (E+1)
    let b':=fun q=>b q+v q F
    obtain ⟨e,he⟩:=ih b'
    let A:=fun q=>if q=p then E else e q
    have hA(q:ℕ)(hq:q∈S):A q=e q:=if_neg (ne_of_lt (hmax q hq))
    refine ⟨A,?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · have hz:(insert q S).filter (fun r=>q<r)=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro r hr
        have hh:=mem_filter.mp hr
        rcases mem_insert.mp hh.1 with rfl|h
        · omega
        · exact (not_lt_of_ge (hmax r h).le) hh.2
      simp [A,E,hz]
    · have hqp:q<p:=hmax q hq
      have hh:(insert p S).filter (fun r=>q<r)=insert p (S.filter (fun r=>q<r)):=by
        ext r
        simp only [mem_filter,mem_insert]
        by_cases h:r=p
        · subst r;simp [hqp]
        · simp [h]
      rw [hh,sum_insert (fun h=>hpS (mem_filter.mp h).1),hA q hq]
      have hSum:(∑r∈S.filter (fun r=>q<r),v q (G r (A r+1)))=
          ∑r∈S.filter (fun r=>q<r),v q (G r (e r+1)):=by
        apply sum_congr rfl
        intro r hr
        rw [hA r (mem_filter.mp hr).1]
      rw [hSum,show A p=E from if_pos rfl,he q hq]
      unfold b' F
      omega

/-- Exact denominator once the descending recurrence has no upward leak.
The seed can be an arbitrarily large rough factor, and no auxiliary
primes occur at all. -/
theorem close {S:Finset ℕ} (hS:PrimeSet S) {u:ℕ} (hu:0<u)
    (huS:∀p∈S,u.Coprime p)
    (a e:ℕ→ℕ)
    (hE:∀p∈S,e p=a p+v p (sig u)+∑q∈S.filter (fun q=>p<q),v p (G q (e q+1)))
    (hNo:∀p∈S,∀q∈S,p<q→¬q∣G p (e p+1))
    (hSafe:u.Coprime (sig (PowProd S e))):
    0<u*PowProd S e ∧ Den (u*PowProd S e)=Den u*PowProd S a := by
  classical
  let R:=PowProd S e
  have hR:0<R:=pow_prod_pos hS _
  have huR:u.Coprime R:=by
    unfold R PowProd
    exact Nat.Coprime.prod_right (fun p hp=>(huS p hp).pow_right _)
  have hw:0<u*R:=Nat.mul_pos hu hR
  refine ⟨hw,?_⟩
  apply Nat.eq_of_factorization_eq (den_pos hw).ne' (Nat.mul_pos (den_pos hu) (pow_prod_pos hS _)).ne'
  intro p
  change v p (Den (u*R))=v p (Den u*PowProd S a)
  rw [den_v hw (sig_pos hw),sigmul huR,v_mul hu hR,v_mul (sig_pos hu) (sig_pos hR),
    v_mul (den_pos hu) (pow_prod_pos hS _),den_v hu (sig_pos hu),powprod_v hS,powprod_v hS]
  by_cases hp:p∈S
  · rw [if_pos hp,if_pos hp]
    have hVu:v p u=0:=factorization_coprime_zero (hS p hp) (huS p hp).symm
    have hSig:v p (sig R)=∑q∈S.filter (fun q=>p<q),v p (G q (e q+1)):=by
      unfold R
      rw [sigma_product hS]
      change (∏q∈S,G q (e q+1)).factorization p=_
      rw [Nat.factorization_prod_apply (fun q hq=>(Gpos _ _ (by omega)).ne')]
      rw [sum_filter]
      apply sum_congr rfl
      intro q hq
      by_cases h:p<q
      · simp [h,v]
      · rw [if_neg h]
        by_cases he:q=p
        · subst q
          exact Nat.factorization_eq_zero_of_not_dvd (own_not_dvd (hS p hp).one_lt (by omega))
        · exact Nat.factorization_eq_zero_of_not_dvd (hNo q hq p hp (by omega))
    rw [hVu,hSig,hE p hp]
    omega
  · rw [if_neg hp,if_neg hp]
    by_cases hPos:0<v p u
    · have hPrime:p.Prime:=by by_contra h;exact hPos.ne' (Nat.factorization_eq_zero_of_not_prime _ h)
      have hpd:p∣u:=Nat.dvd_of_factorization_pos hPos.ne'
      have hSR:v p (sig R)=0:=factorization_coprime_zero hPrime (hSafe.coprime_dvd_left hpd)
      rw [hSR]
      omega
    · omega

#print axioms choose
#print axioms close
end ProbabilisticDescending
