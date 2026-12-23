import PaidWalkPruning
namespace PaidWalkSoundness
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid FinitePoweredPath MixedPoweredPathBound MixedPrimeWalk PaidWalkPruning
set_option maxHeartbeats 10000000

theorem prime_dvd_used {F S B R Z N r} (hP:MixedPrimeWalk.Walk F S B R Z N) (hr:r.Prime) (hDiv:r∣R):r∈used S B := by
  induction hP with
  | start => exact False.elim (hr.not_dvd_one hDiv)
  | @odd S B R Z N k e Z' hP hk hp hRC he hCost hNext ih =>
    rw [used_insert]
    rcases hr.dvd_mul.mp hDiv with h|h
    · exact mem_insert_of_mem (ih h)
    · have hEq:r=base k:=(Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h)
      exact mem_insert.mpr (Or.inl hEq)
  | @even S R Z N e Z' hP hRC he hCost hNext ih =>
    have hU:used S true=insert 2 (used S false):=by simp [used,union_comm]
    rw [hU]
    rcases hr.dvd_mul.mp hDiv with h|h
    · exact mem_insert_of_mem (ih h)
    · have hEq:r=2:=(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
      exact mem_insert.mpr (Or.inl hEq)

theorem append_with_used {F S B R Z N r e Z'} (hP:MixedPrimeWalk.Walk F S B R Z N)
    (hr:r.Prime) (hNew:r∉used S B) (he:0<e) (hCost:r^e∣Z) (hNext:Z'*r^e=Z*G r (e+1)):
    ∃S' B',MixedPrimeWalk.Walk F S' B' (R*r^e) Z' (N+1) ∧ used S' B'=insert r (used S B) := by
  have hRC:R.Coprime r:=(hr.coprime_iff_not_dvd.mpr (fun hd=>hNew (prime_dvd_used hP hr hd))).symm
  rcases hr.eq_two_or_odd with rfl|ho
  · have hb:B=false:=by cases B <;> simp [used] at hNew ⊢
    subst B
    exact ⟨S,true,MixedPrimeWalk.Walk.even hP hRC he hCost hNext,by simp [used,union_comm]⟩
  · let k:ℕ:=(r-3)/2
    have hr2:2≤r:=hr.two_le
    have hBase:base k=r:=by unfold base k;omega
    have hk:k∉S:=by
      intro h
      apply hNew
      apply mem_union_left
      exact mem_image.mpr ⟨k,h,hBase⟩
    have hStep:MixedPrimeWalk.Walk F (insert k S) B (R*(base k)^e) Z' (N+1):=MixedPrimeWalk.Walk.odd hP hk
      (hBase.symm▸hr) (by rwa [hBase]) he (by rwa [hBase]) (by rwa [hBase])
    exact ⟨insert k S,B,by simpa [hBase] using hStep,by rw [used_insert,hBase]⟩

/-- Every successful abstract search continuation yields an actual exact
witness. This proves soundness of the state-space algorithm. -/
theorem finish {n U Z} (hn:0<n) (hA:Accepts n U Z):
    ∀ {S:Finset ℕ} {B:Bool} {R N:ℕ},MixedPrimeWalk.Walk n S B R Z N→used S B=U→∃m:ℕ,0<m∧Den m=n := by
  induction hA with
  | done hC =>
    intro S B R N hP hU
    exact ⟨R,(ExactResidualWitness.walk_ledger hP).1,(ExactResidualWitness.walk_accept hn hP).mpr hC⟩
  | @next U Z r e Z' hr hNew he hCost hNext hTail ih =>
    intro S B R N hP hU
    obtain ⟨S',B',hStep,hU'⟩:=append_with_used hP hr (by rwa [hU]) he hCost hNext
    exact ih hStep (by rw [hU',hU])

theorem sound {n:ℕ} (hn:0<n) (hA:Accepts n ∅ n):∃m:ℕ,0<m∧Den m=n :=
  finish hn hA (MixedPrimeWalk.Walk.start (F:=n)) (by simp [used])

#print axioms sound
end PaidWalkSoundness
