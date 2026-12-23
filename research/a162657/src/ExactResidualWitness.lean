import AllPrimeAcyclicBound
namespace ExactResidualWitness
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid FinitePoweredPath MixedPoweredPathBound MixedPrimeWalk
set_option maxHeartbeats 8000000

/-- For a paid witness candidate with exact integral residual, the
denominator equals the starting stock iff the final residual is coprime
to it. This converts the target into a finite-state acceptance test. -/
theorem exact_iff {F R Z:ℕ} (hF:0<F) (hR:0<R) (hZ:0<Z) (hEq:F*sig R=Z*R):
    Den R=F ↔ F.Coprime Z := by
  have hV (r:ℕ):v r F+v r (sig R)=v r Z+v r R:=by
    have h:=congrArg (v r) hEq
    simpa only [v_mul hF (sig_pos hR),v_mul hZ hR] using h
  constructor
  · intro hD
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left Z hF).ne' (by decide)
    intro r
    rw [Nat.factorization_gcd hF.ne' hZ.ne']
    change min (v r F) (v r Z)=v r 1
    have hd:=congrArg (v r) hD
    rw [den_v hR (sig_pos hR)] at hd
    have hv:=hV r
    rw [show v r 1=0 by simp [v]]
    omega
  · intro hC
    apply Nat.eq_of_factorization_eq (den_pos (U:=sig R) hR).ne' hF.ne'
    intro r
    change v r (Den R)=v r F
    rw [den_v hR (sig_pos hR)]
    have hg:=congrArg (v r) hC.gcd_eq_one
    change v r (F.gcd Z)=v r 1 at hg
    have hh:min (v r F) (v r Z)=0:=by
      unfold v at hg ⊢
      rw [Nat.factorization_gcd hF.ne' hZ.ne'] at hg
      simpa using hg
    have hv:=hV r
    omega

theorem walk_ledger {F S B R Z N} (hP:MixedPrimeWalk.Walk F S B R Z N):0<R∧F*sig R=Z*R := by
  induction hP with
  | start => simp [sig]
  | @odd S B R Z N k e Z' hP hk hr hRC he hPay hNext ih =>
    obtain ⟨hR,hEq⟩:=ih
    refine ⟨Nat.mul_pos hR (pow_pos hr.pos _),?_⟩
    rw [sigmul (hRC.pow_right _),gpow hr,←mul_assoc,hEq]
    calc
      Z*R*G (base k) (e+1)=(Z*G (base k) (e+1))*R:=by ring
      _=_:=by rw [←hNext];ring
  | @even S R Z N e Z' hP hRC he hPay hNext ih =>
    obtain ⟨hR,hEq⟩:=ih
    refine ⟨Nat.mul_pos hR (pow_pos (by decide) _),?_⟩
    rw [sigmul (hRC.pow_right _),gpow Nat.prime_two,←mul_assoc,hEq]
    calc
      Z*R*G 2 (e+1)=(Z*G 2 (e+1))*R:=by ring
      _=_:=by rw [←hNext];ring

theorem walk_accept {F S B R Z N} (hF:0<F) (hP:MixedPrimeWalk.Walk F S B R Z N):Den R=F ↔ F.Coprime Z :=
  exact_iff hF (walk_ledger hP).1 (MixedPoweredPathBound.invariants hF (abstract_path hP)).1 (walk_ledger hP).2

/-- Every exact witness with an acyclic credit graph is captured by the
bounded paid-walk search starting at the target itself. -/
theorem acyclic_witness_path {n m:ℕ} (hn:0<n) (hB:AllPrimeAcyclicBound.Bank m) (hD:Den m=n):
    ∃ S B Z N,MixedPrimeWalk.Walk n S B m Z N ∧ n.Coprime Z ∧ Z≤4*n^2 ∧ m∣(4*n^2).factorial := by
  obtain ⟨S,B,Z,N,hP⟩:=AllPrimeAcyclicBound.extend_ordered hn hB (MixedPrimeWalk.Walk.start (F:=n)) (Nat.coprime_one_left m) (by rw [hD])
  simp only [one_mul] at hP
  exact ⟨S,B,Z,N,hP,(walk_accept hn hP).mp hD,(MixedPoweredPathBound.finite hn (abstract_path hP)).1,factorial_bound hn hP⟩

/-- If every bounded paid walk fails the coprimality test, any exact
witness requires a genuine cycle (no source-removal ordering). -/
theorem no_walk_requires_cycle {n m:ℕ} (hn:0<n) (hD:Den m=n)
    (hNo:∀ S B R Z N,MixedPrimeWalk.Walk n S B R Z N→¬n.Coprime Z):¬AllPrimeAcyclicBound.Bank m := by
  intro hB
  obtain ⟨S,B,Z,N,hP,hC,_,_⟩:=acyclic_witness_path hn hB hD
  exact hNo S B m Z N hP hC

#print axioms exact_iff
#print axioms acyclic_witness_path
#print axioms no_walk_requires_cycle
end ExactResidualWitness
