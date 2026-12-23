import RevisitGeometricRewrite
namespace RevisitPrimePowerBound
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformPoweredDescendantSteering Finset
set_option maxHeartbeats 9000000

/-- The divisor consumed by a canonical move at length L is at
least p^L, independent of which divisor d of L is chosen. -/
theorem consume_lower {p L d:ℕ} (_hp:p.Prime) (hd:0<d) (hL0:0<L) (hL:d∣L):
    p^L≤p^d*(G p L/G p d):=by
  let C:=G p d
  let U:=G p L/C
  have hC:0<C:=Gpos _ _ hd
  have hD:d≤L:=Nat.le_of_dvd hL0 hL
  have hCL:C∣G p L:=by obtain ⟨k,hk⟩:=hL;rw [hk];exact period_funding (dvd_refl _)
  have hA:G p L=C*U:=(Nat.mul_div_cancel' hCL).symm
  have hGeom (t:ℕ):G p ((L-d)+t)=G p (L-d)+p^(L-d)*G p t:=by
    induction t with
    | zero=>simp [G]
    | succ t ih=>rw [show L-d+(t+1)=L-d+t+1 by omega,Gsucc,Gsucc,ih,pow_add];ring
  have hG:=hGeom d
  rw [show L-d+d=L by omega,hA] at hG
  change C*U=G p (L-d)+p^(L-d)*C at hG
  have hLe:p^(L-d)*C≤U*C:=by rw [mul_comm U C,hG];exact Nat.le_add_left _ _
  have hh:p^(L-d)≤U:=Nat.le_of_mul_le_mul_right hLe hC
  calc
    _=p^d*p^(L-d):=by rw [←pow_add];congr 1;omega
    _≤p^d*U:=Nat.mul_le_mul_left _ hh

/-- Every prime power in any canonical paid path has size at
most 16n^4, regardless of the total number of moves. -/
theorem canonical_bound {n m Z k:ℕ} (hn:0<n) (h:RevisitCanonicalWalk.Walk true n m Z k):
    ∀ r : ℕ, r.Prime → r ^ (v r m) ≤ (4*n^2)^2:=by
  induction h with
  | start =>
    intro r hr
    have hC:1≤4*n^2:=Nat.succ_le_of_lt (by positivity)
    simp [v]
    exact Nat.one_le_pow _ _ hC
  | @step m Z k p e d R W h hp hd hR hC hm hPay hEq hDiv ih =>
    intro r hr
    have hm0:0<m:=(RevisitPaidWalk.invariants hn (RevisitCanonicalWalk.to_paid hn h)).1
    have hZ:=RevisitPaidWalk.residual_bound hn (RevisitCanonicalWalk.to_paid hn h)
    have hD:d∣e+1:=hDiv rfl
    have hLeg:p^d*G p (e+1)∣Z*G p (e+1+d):=by
      rw [show e+1+d=e+d+1 by omega,hEq]
      exact ⟨W,by ring⟩
    have hRewrite: p^d*(G p (e+1)/G p d)∣Z:=
      (RevisitGeometricRewrite.rewrite_iff hp hd hD).mp hLeg
    have hZ0:0<Z:=(RevisitPaidWalk.invariants hn (RevisitCanonicalWalk.to_paid hn h)).2.1
    have hPZ:p^(e+1)≤Z:=(consume_lower hp hd (by omega) hD).trans (Nat.le_of_dvd hZ0 hRewrite)
    by_cases he:r=p
    · subst r
      have hVR:v p R=0:=factorization_coprime_zero hp hC
      have hVm:v p m=e:=by rw [hm,v_mul (pow_pos hp.pos _) hR,v_qpow hp,hVR];simp
      rw [v_mul hm0 (pow_pos hp.pos _),hVm,v_qpow hp]
      simp only [if_pos rfl]
      have hdL:d≤e+1:=Nat.le_of_dvd (by omega) hD
      have hE:e+d≤2*(e+1):=by omega
      calc
        _≤p^(2*(e+1)):=Nat.pow_le_pow_right hp.pos hE
        _=(p^(e+1))^2:=by rw [mul_comm,pow_mul]
        _≤Z^2:=Nat.pow_le_pow_left hPZ _
        _≤_:=Nat.pow_le_pow_left hZ _
    · rw [v_mul hm0 (pow_pos hp.pos _),v_qpow hp,if_neg he,add_zero]
      exact ih r hr

theorem all_bound {B:Bool} {n m Z k:ℕ} (hn:0<n) (h:RevisitCanonicalWalk.Walk B n m Z k):
    ∀ r : ℕ, r.Prime → r ^ (v r m) ≤ (4*n^2)^2:=by
  cases B
  · obtain ⟨k',h'⟩:=RevisitCanonicalWalk.normalize hn h
    exact canonical_bound hn h'
  · exact canonical_bound hn h

#print axioms consume_lower
#print axioms all_bound
end RevisitPrimePowerBound
