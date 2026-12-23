import LocalDenominatorControl
namespace RoughTargetPool
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 10000000

/-- A finite pool of odd primes supplies every strictly positive bounded
charge vector on an arbitrary fixed receiver support. No return gate is
needed when the old target factor already funds the helper. -/
theorem finite_pool {S:Finset ℕ} (hS:PrimeSet S) {K:ℕ} (_hK:0<K) :
    ∃ F:Finset ℕ, PrimeSet F ∧ Disjoint F S ∧
      ∀ j:ℕ→ℕ,(∀p∈S,0<j p ∧ j p≤K)→
      ∃r∈F,∀p∈S,v p (r+1)=j p := by
  classical
  let I := (↑S → Fin K)
  let k (i:I) (p:ℕ):ℕ := if hp:p∈S then (i ⟨p,hp⟩).val+1 else 1
  have hex:∀i:I,∃r:ℕ,r.Prime ∧ S.sup id<r ∧ ∀p∈S,v p (r+1)=k i p:=by
    intro i
    obtain ⟨z,hz,hZ⟩:=SquarefreeMixedProfile.mixed_crt hS (k i)
    have hN:0<PowProd S (fun p=>k i p+1):=pow_prod_pos hS _
    obtain ⟨r,hrB,hr,hrZ⟩:=Nat.forall_exists_prime_gt_and_modEq (S.sup id+2) hN.ne' hz
    refine ⟨r,hr,by omega,?_⟩
    intro p hp
    apply SquarefreeMixedProfile.exact_mixed (hS p hp)
    · intro h
      simp [k,hp] at h
    · exact ((hrZ.of_dvd (dvd_prod_of_mem _ hp)).trans (hZ p hp))
  choose r hr using hex
  let F:Finset ℕ:=univ.image r
  refine ⟨F,?_,?_,?_⟩
  · intro q hq
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
    exact (hr i).1
  · rw [disjoint_left]
    intro q hq hqS
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hq
    have hle:r i≤S.sup id:=le_sup (f:=id) hqS
    exact (not_lt_of_ge hle) (hr i).2.1
  · intro j hj
    let i:I:=fun p=>⟨j p.val-1,by have hh:=hj p.val p.prop;omega⟩
    refine ⟨r i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
    intro p hp
    rw [(hr i).2.2 p hp]
    have hh:=hj p hp
    simp [k,hp,i]
    omega

#print axioms finite_pool
end RoughTargetPool
