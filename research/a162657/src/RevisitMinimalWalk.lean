import RevisitMinimalDecomposition
import RevisitCanonicalWalk
import RevisitDecision
namespace RevisitMinimalWalk
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000

inductive Walk (n:ℕ):ℕ→ℕ→ℕ→Prop
  | start:Walk n 1 n 0
  | step {m Z k p e d R W:ℕ} (h:Walk n m Z k) (hp:p.Prime) (hd:0<d)
      (hR:0<R) (hC:p.Coprime R) (hm:m=p^e*R)
      (hDiv:d∣e+1)
      (hGate:∀j:ℕ,G p (e+1)∣Z*G p j↔d∣j)
      (hPay:p^d∣Z) (hEq:Z*G p (e+d+1)=W*p^d*G p (e+1)):
      Walk n (m*p^d) W (k+1)

theorem to_canonical {n m Z k:ℕ} (h:Walk n m Z k):
    RevisitCanonicalWalk.Walk true n m Z k:=by
  induction h with
  | start=>exact RevisitCanonicalWalk.Walk.start
  | step h hp hd hR hC hm hDiv hGate hPay hEq ih=>
    exact RevisitCanonicalWalk.Walk.step ih hp hd hR hC hm hPay hEq (fun _=>hDiv)

theorem lift_row {p e Z E V:ℕ} (hp:p.Prime)
    (h:RevisitMinimalDecomposition.Path p e Z E V) {n R:ℕ}
    (hR:0<R) (hC:p.Coprime R):
    ∀{k:ℕ},Walk n (p^e*R) Z k→∃k':ℕ,Walk n (p^E*R) V k':=by
  induction h with
  | nil e Z=>intro k hk;exact ⟨k,hk⟩
  | @cons e Z g W E V hg hDiv hGate hPay hEq tail ih=>
    intro k hk
    have hNew:Walk n ((p^e*R)*p^g) W (k+1):=
      Walk.step hk hp hg hR hC rfl hDiv hGate hPay hEq
    have hForm:(p^e*R)*p^g=p^(e+g)*R:=by rw [pow_add];ring
    rw [hForm] at hNew
    exact ih hNew

/-- Full global endpoint equivalence: all arbitrary paid arithmetic
paths may be replaced by walks where the only decision at each
state is which prime to use. Its increment is uniquely minimal. -/
theorem normalize {B:Bool} {n m Z k:ℕ} (hn:0<n)
    (h:RevisitCanonicalWalk.Walk B n m Z k):
    ∃k':ℕ,Walk n m Z k':=by
  induction h with
  | start=>exact ⟨0,Walk.start⟩
  | @step m Z k p e d R W h hp hd hR hC hm hPay hEq hDiv ih=>
    obtain ⟨k',hk⟩:=ih
    have hZ:0<Z:=(RevisitPaidWalk.invariants hn (RevisitCanonicalWalk.to_paid hn h)).2.1
    have hRow:=RevisitMinimalDecomposition.decompose hp d hZ hPay hEq
    rw [hm] at hk
    obtain ⟨j,hJ⟩:=lift_row hp hRow hR hC hk
    have hForm:m*p^d=p^(e+d)*R:=by rw [hm,pow_add];ring
    exact ⟨j,hForm ▸ hJ⟩

theorem solve_iff {n:ℕ} (hn:0<n):
    RevisitDecision.solve n=true↔∃m Z k:ℕ,Walk n m Z k∧n.Coprime Z:=by
  constructor
  · intro h
    obtain ⟨m,Z,k,hW,hC⟩:=(RevisitDecision.solve_iff hn).mp h
    obtain ⟨j,hJ⟩:=normalize hn hW
    exact ⟨m,Z,j,hJ,hC⟩
  · rintro ⟨m,Z,k,hW,hC⟩
    exact (RevisitDecision.solve_iff hn).mpr ((RevisitCanonicalWalk.accepting_iff hn).mpr ⟨m,Z,k,to_canonical hW,hC⟩)

#print axioms normalize
#print axioms solve_iff
end RevisitMinimalWalk
