import Mathlib.Tactic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators
namespace Erdos270Plateau

def term (n k : ℕ) : ℚ := (n.factorial : ℚ) / (n+k).factorial
def tail (n k : ℕ) : ℚ := (n.factorial : ℚ) / ((k-1 : ℕ) * (n+k-1).factorial : ℕ)

/-- A constant plateau telescopes exactly, without enumerating its indices. -/
theorem tail_sub (n k : ℕ) (hk : 2 ≤ k) :
    tail n k - tail (n+1) k = term n k := by
  unfold tail term
  have h1 : n+k=(n+k-1)+1 := by omega
  have h2 : n+1+k-1=n+k := by omega
  have hk0 : k-1 ≠ 0 := by omega
  have hfac : (n+k).factorial = (n+k)*(n+k-1).factorial := by
    conv_lhs => rw [h1,Nat.factorial_succ]
    rw [← h1]
  rw [h2,Nat.factorial_succ,hfac]
  push_cast
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn' : ((n+k-1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+k-1)
  have hk' : ((k-1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hk0
  have hnk : (n:ℚ)+(k:ℚ) ≠ 0 := by positivity
  have hkpos : (1:ℚ) < k := by exact_mod_cast (by omega : 1<k)
  have hz : (k:ℚ)-1 ≠ 0 := ne_of_gt (by linarith)
  have hz' : -1+(k:ℚ) ≠ 0 := by linarith
  field_simp [hz,hz']
  <;> rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] <;> ring

theorem plateau_sum (a l k : ℕ) (hk : 2 ≤ k) :
    (∑ i ∈ Finset.range l, term (a+i) k) = tail a k-tail (a+l) k := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih]
    rw [← tail_sub (a+l) k hk]
    rw [show a+(l+1)=a+l+1 by omega]
    ring

/-- The cutoff between adjacent admissible height intervals has an exact gap. -/
theorem tail_succ (n k : ℕ) (hk : 1 ≤ k) :
    tail n (k+1) = term n k / (k:ℚ) := by
  unfold tail term
  simp only [Nat.add_sub_cancel]
  have h : (n+(k+1)-1)=n+k := by omega
  rw [h]
  push_cast
  ring

#print axioms tail_sub
#print axioms plateau_sum
#print axioms tail_succ
end Erdos270Plateau
