import Triples
import Formula
import Mathlib.Algebra.BigOperators.Intervals
open Finset
namespace GridGeometry

theorem sum_twice (n d : ℕ) (q : ℕ) (hq : d*q ≤ n) :
    2 * ((∑ t ∈ Icc 1 q, (n-d*t) : ℕ) : ℤ) =
      2*(q:ℤ)*n - d*(q:ℤ)*(q+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq' : d*q ≤ n := (Nat.mul_le_mul_left d (Nat.le_succ q)).trans hq
    have h := ih hq'
    rw [sum_Icc_succ_top (by omega),Nat.cast_add,Nat.cast_sub hq]
    push_cast at h ⊢
    ring_nf at h ⊢
    linarith only [h]

theorem twice_T (n d : ℕ) : 2*(GridTriples.T n d : ℤ) = GridCount.twiceSum n d := by
  unfold GridTriples.T GridCount.twiceSum
  apply sum_twice
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self n d

theorem cast_choose4 (n : ℕ) (hn : 3 ≤ n) :
    24*(n.choose 4 : ℤ) = (n:ℤ)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 4
  norm_num [Nat.descFactorial] at h
  have h' := congrArg (fun x : ℕ => (x:ℤ)) h
  push_cast [Nat.cast_sub (show 1≤n by omega), Nat.cast_sub (show 2≤n by omega),
    Nat.cast_sub (show 3≤n by omega)] at h'
  nlinarith only [h']

#print axioms twice_T
#print axioms cast_choose4
end GridGeometry
