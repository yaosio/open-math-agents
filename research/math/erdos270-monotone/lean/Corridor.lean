import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

namespace Erdos270Corridor

def D (s n : ℕ) : ℕ := (n+1).ascFactorial (s*n+s)

/-- The denominator chain for all heights in the integer-slope corridor. -/
theorem D_succ (s n : ℕ) (hs : 0 < s) :
    D s (n+1) = D s n * (s+1) * ((s+1)*(n+1)+1).ascFactorial s := by
  unfold D
  let h := s*n+s
  have hh : 0 < h := by dsimp [h]; positivity
  have he : s*(n+1)+s=(h-1)+(s+1) := by dsimp [h]; rw [Nat.mul_add]; omega
  have hh1 : h=(h-1)+1 := by omega
  have hs1 : n+2+(h-1)=(s+1)*(n+1) := by
    dsimp [h] at *
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  change (n+1+1).ascFactorial (s*(n+1)+s) =
    (n+1).ascFactorial h * (s+1) * ((s+1)*(n+1)+1).ascFactorial s
  rw [he, ← Nat.ascFactorial_mul_ascFactorial, show n+1+1=n+2 by omega, hs1]
  have hsplit (x r : ℕ) : x.ascFactorial (r+1) = x * (x+1).ascFactorial r := by
    rw [Nat.add_comm r 1, ← Nat.ascFactorial_mul_ascFactorial]
    simp [Nat.ascFactorial]
  have hsplit2 : (n+1).ascFactorial h = (n+1)*(n+2).ascFactorial (h-1) := by
    nth_rewrite 1 [hh1]
    exact hsplit (n+1) (h-1)
  rw [hsplit2,hsplit]
  ring

theorem D_dvd_succ (s n : ℕ) (hs : 0<s) : D s n ∣ D s (n+1) := by
  rw [D_succ s n hs]
  rw [Nat.mul_assoc]
  exact dvd_mul_right _ _

/-- Every term with height within the upper integer-slope envelope has
denominator dividing the chain's denominator at that index. -/
theorem term_den_dvd {s n k : ℕ} (hk : k ≤ s*n+s) :
    (n+1).ascFactorial k ∣ D s n := by
  unfold D
  rw [← Nat.add_sub_cancel' hk, ← Nat.ascFactorial_mul_ascFactorial]
  exact dvd_mul_right _ _

#print axioms D_succ
#print axioms D_dvd_succ
#print axioms term_den_dvd
end Erdos270Corridor
