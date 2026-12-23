import RevisitDivisorDecomposition
namespace RevisitCanonicalWalk
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000

/-- Exact arithmetic-row walks. The flag selects arbitrary positive
increments or increments dividing the current geometric length. -/
inductive Walk (divOnly:Bool) (n:ℕ):ℕ→ℕ→ℕ→Prop
  | start:Walk divOnly n 1 n 0
  | step {m Z k p e d R W:ℕ} (h:Walk divOnly n m Z k) (hp:p.Prime) (hd:0<d)
      (hR:0<R) (hC:p.Coprime R) (hm:m=p^e*R)
      (hPay:p^d∣Z)
      (hEq:Z*G p (e+d+1)=W*p^d*G p (e+1))
      (hDiv:divOnly=true→d∣e+1):
      Walk divOnly n (m*p^d) W (k+1)

theorem to_paid {B:Bool} {n m Z k:ℕ} (hn:0<n) (h:Walk B n m Z k):
    RevisitPaidWalk.Walk n m Z k:=by
  induction h with
  | start=>exact RevisitPaidWalk.Walk.start
  | step h hp hd hR hC hm hPay hEq hDiv ih=>
    exact RevisitPaidTransition.extend hn ih hp hd hR hC hm hPay hEq

theorem lift_row_path {p e Z E V:ℕ} (hp:p.Prime)
    (h:RevisitDivisorDecomposition.Path p e Z E V) {n R:ℕ}
    (hR:0<R) (hC:p.Coprime R):
    ∀{k:ℕ},Walk true n (p^e*R) Z k→∃k':ℕ,Walk true n (p^E*R) V k':=by
  induction h with
  | nil e Z=>intro k hk;exact ⟨k,hk⟩
  | @cons e Z g W E V hg hdiv hPay hEq tail ih =>
    intro k hk
    have hStep:Walk true n ((p^e*R)*p^g) W (k+1):=
      Walk.step hk hp hg hR hC rfl hPay hEq (fun _=>hdiv)
    have hForm:(p^e*R)*p^g=p^(e+g)*R:=by rw [pow_add];ring
    rw [hForm] at hStep
    exact ih hStep

/-- Every paid arithmetic-row walk has a divisor-only walk to the
same final m and residual. Hence the simpler local move rule loses
no accepting path, for every target n. -/
theorem normalize {n m Z k:ℕ} (hn:0<n) (h:Walk false n m Z k):
    ∃k':ℕ,Walk true n m Z k':=by
  induction h with
  | start=>exact ⟨0,Walk.start⟩
  | @step m Z k p e d R W h hp hd hR hC hm hPay hEq hDiv ih =>
    obtain ⟨k',hk⟩:=ih
    have hZ:0<Z:=(RevisitPaidWalk.invariants hn (to_paid hn h)).2.1
    have hr:=RevisitDivisorDecomposition.decompose hp d hZ hPay hEq
    rw [hm] at hk
    obtain ⟨k'',hh⟩:=lift_row_path hp hr hR hC hk
    have hForm:m*p^d=p^(e+d)*R:=by rw [hm,pow_add];ring
    exact ⟨k'',hForm ▸ hh⟩

/-- Equivalence of accepting arithmetic walks with and without
the divisor restriction. -/
theorem accepting_iff {n:ℕ} (hn:0<n):
    (∃m Z k:ℕ,Walk false n m Z k∧n.Coprime Z)↔
    ∃m Z k:ℕ,Walk true n m Z k∧n.Coprime Z:=by
  constructor
  · rintro ⟨m,Z,k,h,hC⟩
    obtain ⟨k',h'⟩:=normalize hn h
    exact ⟨m,Z,k',h',hC⟩
  · rintro ⟨m,Z,k,h,hC⟩
    have hh:Walk false n m Z k:=by
      clear hC
      induction h with
      | start=>exact Walk.start
      | step h hp hd hR hC hm hPay hEq hDiv ih=>
        exact Walk.step ih hp hd hR hC hm hPay hEq (by simp)
    exact ⟨m,Z,k,hh,hC⟩

#print axioms normalize
#print axioms accepting_iff
end RevisitCanonicalWalk
