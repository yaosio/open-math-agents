import Mathlib.Tactic
namespace OrbitSubdivision
open Equiv

/-- Reachability of all old successor edges survives subdivision. -/
theorem lift_pow {A B : Type*} (p : Perm A) (q : Perm B) (f : A → B)
    (edge : ∀ a, ∃ m : Nat, (q^m) (f a)=f (p a)) (a : A) (n : Nat) :
    ∃ m : Nat, (q^m) (f a)=f ((p^n) a) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨t,ht⟩ := edge ((p^n) a)
    refine ⟨t+m,?_⟩
    rw [pow_add,Perm.mul_apply,hm,ht,pow_succ',Perm.mul_apply]

/-- Subdividing a permutation cycle keeps every old vertex in the same
    cycle; if every added vertex is reachable from the old cycle, the
    expanded permutation is itself a single cycle. -/
theorem cycle_of_subdivision {A B : Type*} (p : Perm A) (q : Perm B) (f : A → B)
    (a₀ : A)
    (old : ∀ a : A,∃ n : Nat,(p^n) a₀=a)
    (edge : ∀ a,∃ m : Nat,(q^m) (f a)=f (p a))
    (cover : ∀ b : B,∃ a : A,∃ m : Nat,(q^m) (f a)=b) :
    ∀ b : B,∃ t : Nat,(q^t) (f a₀)=b := by
  intro b
  obtain ⟨a,m,hm⟩ := cover b
  obtain ⟨n,hn⟩ := old a
  obtain ⟨t,ht⟩ := lift_pow p q f edge a₀ n
  refine ⟨m+t,?_⟩
  rw [pow_add,Perm.mul_apply,ht,hn,hm]

/-- Increasing the window length by a padding of at most r letters
    preserves each width-n interval bound, widened by r. -/
theorem interval_padding (lo n r h z extra : Int)
    (safe : lo ≤ h+z ∧ h+z ≤ lo+n)
    (pad : 0≤extra ∧ extra≤r) :
    lo ≤ h+extra+z ∧ h+extra+z ≤ lo+n+r := by omega

end OrbitSubdivision
#print axioms OrbitSubdivision.lift_pow
#print axioms OrbitSubdivision.cycle_of_subdivision
#print axioms OrbitSubdivision.interval_padding
