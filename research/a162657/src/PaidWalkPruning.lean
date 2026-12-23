import ExactResidualWitness
namespace PaidWalkPruning
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid FinitePoweredPath
set_option maxHeartbeats 9000000

/-- A finite sequence of fully funded distinct prime-power payments
with exact residual updates, ending when the starting target and the
residual are coprime. -/
inductive Accepts (n:ℕ):Finset ℕ→ℕ→Prop
  | done {U Z} (hC:n.Coprime Z):Accepts n U Z
  | next {U:Finset ℕ} {Z r e Z':ℕ} (hr:r.Prime) (hNew:r∉U) (he:0<e)
      (hCost:r^e∣Z) (hNext:Z'*r^e=Z*G r (e+1)) (hTail:Accepts n (insert r U) Z'):
      Accepts n U Z

theorem preserve {p r e Z Z':ℕ} (hp:p.Prime) (hr:r.Prime) (hne:p≠r)
    (hP:p∣Z) (hNext:Z'*r^e=Z*G r (e+1)):p∣Z' := by
  have hd:p∣Z'*r^e:=by rw [hNext];exact dvd_mul_of_dvd_left hP _
  rcases hp.dvd_mul.mp hd with h|h
  · exact h
  · exact False.elim (hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h)))

/-- A used target prime still dividing the residual can never be removed:
subsequent steps may spend other primes but cannot spend it again. -/
theorem dead_used {n U Z p} (hp:p.Prime) (hpN:p∣n) (hpU:p∈U) (hpZ:p∣Z):¬Accepts n U Z := by
  intro hA
  induction hA with
  | done hC =>
    have hd:=Nat.dvd_gcd hpN hpZ
    rw [hC.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  | @next U Z r e Z' hr hNew he hCost hNext hTail ih =>
    have hne:p≠r:=fun h=>hNew (h▸hpU)
    exact ih (mem_insert_of_mem hpU) (preserve hp hr hne hpZ hNext)

/-- A successful step at a target prime must spend the full power of
that prime currently available in the residual. Otherwise the unpaid
part survives forever by dead_used. -/
-- U is a finite set in the substantive statement.
theorem full_target_cost {n Z r e Z':ℕ} {U:Finset ℕ} (hZ:0<Z) (hr:r.Prime)
    (hN:r∣n) (he:0<e) (_hCost:r^e∣Z) (hNext:Z'*r^e=Z*G r (e+1))
    (hTail:Accepts n (insert r U) Z'):e=v r Z := by
  have hZ':0<Z':=lt_trans hZ (MixedPoweredPathBound.step_strict hr.pos he hZ hNext)
  have hQuiet:v r (G r (e+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hr.one_lt (by omega))
  have hV:=congrArg (v r) hNext
  rw [v_mul hZ' (pow_pos hr.pos _),v_mul hZ (Gpos _ _ (by omega)),hQuiet, v_qpow hr] at hV
  have hNo:¬r∣Z':=fun hh=>(dead_used hr hN (mem_insert_self r U) hh) hTail
  have h0:v r Z'=0:=Nat.factorization_eq_zero_of_not_dvd hNo
  rw [h0] at hV
  simp at hV
  exact hV

/-- Any completed paid walk embeds into the abstract search. -/
def used (S:Finset ℕ) (B:Bool):Finset ℕ:=S.image base ∪ if B then {2} else ∅

theorem used_odd {S:Finset ℕ} {B:Bool} {k:ℕ} (hk:k∉S):base k∉used S B := by
  intro h
  rcases mem_union.mp h with h|h
  · obtain ⟨j,hj,he⟩:=mem_image.mp h
    have hEq:j=k:=by unfold base at he;omega
    exact hk (hEq▸hj)
  · cases B <;> simp [base] at h

theorem used_insert (S:Finset ℕ) (B:Bool) (k:ℕ):used (insert k S) B=insert (base k) (used S B):=by
  simp [used,image_insert,insert_union]

theorem embed {F S B R Z N n} (hP:MixedPrimeWalk.Walk F S B R Z N):
    Accepts n (used S B) Z → Accepts n ∅ F := by
  induction hP with
  | start => simp [used]
  | @odd S B R Z N k e Z' hP hk hr hRC he hCost hNext ih =>
    intro hTail
    rw [used_insert] at hTail
    exact ih (Accepts.next hr (used_odd hk) he hCost hNext hTail)
  | @even S R Z N e Z' hP hRC he hCost hNext ih =>
    intro hTail
    have hNew:2∉used S false:=by
      simp only [used,Bool.false_eq_true,if_false,union_empty,mem_image,not_exists]
      intro j
      rintro ⟨hj,hj2⟩
      unfold base at hj2;omega
    have hU:used S true=insert 2 (used S false):=by simp [used,union_comm]
    rw [hU] at hTail
    exact ih (Accepts.next Nat.prime_two hNew he hCost hNext hTail)

/-- Failure of this concrete paid-state search rules out every acyclic
witness of the original denominator conjecture. -/
theorem no_accept_requires_cycle {n m:ℕ} (hn:0<n) (hD:Den m=n) (hNo:¬Accepts n ∅ n):¬AllPrimeAcyclicBound.Bank m := by
  intro hB
  obtain ⟨S,B,Z,N,hP,hC,_,_⟩:=ExactResidualWitness.acyclic_witness_path hn hB hD
  exact hNo (embed hP (Accepts.done hC))

#print axioms dead_used
#print axioms full_target_cost
#print axioms no_accept_requires_cycle
end PaidWalkPruning
