import FiveCoreRows
import Mathlib.Tactic
namespace FiveCoreCycles
open Equiv Equiv.Perm FiveRegister FiveOrbitCertificate FiveCoreRows
set_option maxHeartbeats 0

def nextPerm {n m:Nat} (D:CoreRows n m):Perm (Fin m):=
  ⟨D.next,D.prev,D.left,D.right⟩

theorem core_pow {n m:Nat} (D:CoreRows n m) (i:Fin m) (e:Nat):
    ((core D).p^e) (D.state i)=D.state ((nextPerm D^e) i):=by
  induction e with
  | zero=>simp
  | succ e ih=>
    rw [pow_succ',pow_succ',mul_apply,mul_apply,ih,(core_state D _).2.1]
    rfl

/-- A cycle of the small, explicitly represented core is certified
by a common root index and a power witness for every index of its rank.
No pairwise search over core states is needed. -/
theorem core_cycle {n m:Nat} (D:CoreRows n m) (r:Nat)
    (hr:∀i,D.rank (D.next i)=D.rank i)
    (base:Fin m)
    (reach:∀i,D.rank i=r→∃e:Nat,(nextPerm D^e) base=i):
    (core D).p.IsCycleOn ((C (core D)).filter (fun x=>(core D).rank x=r):Set (State n)):=by
  classical
  let T:Finset (State n):=(C (core D)).filter (fun x=>(core D).rank x=r)
  have index {x:State n} (hx:x∈T):∃i,D.state i=x∧D.rank i=r:=by
    obtain ⟨HC,HR⟩:=Finset.mem_filter.mp hx
    obtain ⟨i,rfl⟩:=(mem_core D x).1 HC
    exact ⟨i,rfl,((core_state D i).2.2.1).symm.trans HR⟩
  have mem (i:Fin m) (h:D.rank i=r):D.state i∈T:=
    Finset.mem_filter.mpr ⟨(core_state D i).1,((core_state D i).2.2.1).trans h⟩
  refine ⟨⟨?_,(core D).p.injective.injOn,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,rfl,hi⟩:=index hx
    rw [(core_state D i).2.1]
    exact mem _ ((hr i).trans hi)
  · intro x hx
    obtain ⟨i,rfl,hi⟩:=index hx
    have H:D.rank (D.prev i)=r:=by rw [←hr (D.prev i),D.right i,hi]
    exact ⟨D.state (D.prev i),mem _ H,by rw [(core_state D (D.prev i)).2.1,D.right]⟩
  · intro x hx y hy
    obtain ⟨i,rfl,hi⟩:=index hx
    obtain ⟨j,rfl,hj⟩:=index hy
    obtain ⟨e,he⟩:=reach i hi
    obtain ⟨f,hf⟩:=reach j hj
    have E:((core D).p^e) (D.state base)=D.state i:=by rw [core_pow,he]
    have F:((core D).p^f) (D.state base)=D.state j:=by rw [core_pow,hf]
    rw [←E,←F]
    exact SameCycle.rfl.pow_right.symm.trans SameCycle.rfl.pow_right
end FiveCoreCycles
#print axioms FiveCoreCycles.core_cycle
