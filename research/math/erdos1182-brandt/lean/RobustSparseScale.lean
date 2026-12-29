import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace BrandtSparse

/-- Robust version of the existing BrandtSparse.scale arithmetic lemma.
The host has m+a=2*n-1-h vertices, so h vertices of slack may be lost.
Everything in lists/growth/move depends only on the three conclusions. -/
theorem scale_robust {n s a m d q D E h : ℕ}
    (hd : 0 < D) (big : 100*D ≤ n) (loss : 6*h ≤ D)
    (hs : s ≤ n) (ha : D ≤ a) (hsa : a < s)
    (low : 2*n ≤ s + d*D + h) (upper : s*d+E ≤ 2*n+2*s+2)
    (lt : d < s) (hsize : m+a+h+1 = 2*n) (hpriv : 2*(m+a) ≤ a*D+3*a)
    (hq : q = (d+1)/2) :
    3*q ≤ a ∧ 80*D + 8*q*D ≤ 5*m ∧
    (s-a)*(m+a) + (2*(s-a)*d + E)*D + E*D < a*(10*D) := by
  have hhD : h < D := by omega
  have d100 : 100 ≤ d := by
    by_contra! c
    have t := Nat.mul_le_mul_right D (show d ≤ 99 by omega)
    omega
  have deq : (s-D)*d + D*d = s*d := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  rw [mul_comm D d] at deq
  have sd : (s-D)*d + E ≤ 3*s+h+2 := by omega
  have slim := Nat.mul_le_mul_left (s-D) d100
  rw [mul_comm (s-D) 100] at slim
  have ssmall : 96*s ≤ 100*D := by omega
  have ssmall' : 97*s ≤ 100*D+h+2 := by omega
  have D97 : 97 ≤ D := by omega
  have ek : (s-a)*d + E ≤ 3*s+h+2 := by
    have := Nat.mul_le_mul_right d (show s-a ≤ s-D by omega)
    omega
  have t4 := Nat.mul_le_mul_left (s-D) (show 4 ≤ d by omega)
  rw [mul_comm (s-D) 4] at t4
  have bd : d*D ≤ 2*n+2*D := by omega
  have bq : 2*q*D ≤ 2*n+3*D := by
    have := Nat.mul_le_mul_right D (show 2*q ≤ d+1 by omega)
    rw [add_mul, one_mul] at this
    omega
  have comp : 3*q ≤ a :=
    Nat.le_of_mul_le_mul_right (show 3*q*D ≤ a*D by
      have heq : 2*(3*q*D) = 3*(2*q*D) := by ring
      omega) hd
  refine ⟨comp, ?_, ?_⟩
  · have : 8*q*D = 4*(2*q*D) := by ring
    omega
  · have km := Nat.mul_le_mul_left (s-a) (show m+a ≤ (d+2)*D by
      rw [add_mul]; omega)
    have kl : 3*((s-a)*d)+2*(s-a)+2*E < 10*a := by omega
    have kn := Nat.mul_lt_mul_of_pos_right kl hd
    calc
      _ ≤ (s-a)*((d+2)*D) + (2*(s-a)*d + E)*D + E*D := by omega
      _ = (3*((s-a)*d)+2*(s-a)+2*E)*D := by ring
      _ < 10*a*D := kn
      _ = _ := by ring

end BrandtSparse

#print axioms BrandtSparse.scale_robust
