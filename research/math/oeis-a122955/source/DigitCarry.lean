import Mathlib.Data.Nat.Digits.Defs
import Lean.Elab.Tactic.Omega

namespace FiveDigits

def sum10 (n : ℕ) : ℕ := (Nat.digits 10 n).sum

def odd10 (n : ℕ) : ℕ := ((Nat.digits 10 n).map (fun d => d % 2)).sum

def w (d : ℕ) : ℕ := 5*(d%2)+d/2

def weighted10 (n : ℕ) : ℕ := ((Nat.digits 10 n).map w).sum

theorem digitCarry (n c : ℕ) (hc : c≤4) :
    sum10 (5*n+c) = weighted10 n + c := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      unfold sum10 weighted10
      simp only [Nat.mul_zero, zero_add, Nat.digits_zero, List.map_nil, List.sum_nil]
      by_cases h : c=0
      · simp [h]
      · rw [Nat.digits_of_lt 10 c h (by omega)]
        simp
    · have hp : 0<n := Nat.pos_of_ne_zero hn
      have hq : n/10<n := Nat.div_lt_self hp (by decide)
      have hd : n%10<10 := Nat.mod_lt _ (by decide)
      have hcarry : n%10/2≤4 := by omega
      have he : 5*n+c=(5*(n%10%2)+c)+10*(5*(n/10)+n%10/2) := by omega
      have hlo : 5*(n%10%2)+c<10 := by omega
      have hnz : 5*(n%10%2)+c≠0 ∨ 5*(n/10)+n%10/2≠0 := by omega
      unfold sum10 weighted10
      rw [he,Nat.digits_add 10 (by decide) _ _ hlo hnz,Nat.digits_def' (by decide) hp]
      simp only [List.sum_cons,List.map_cons]
      have hi := ih (n/10) hq (n%10/2) hcarry
      unfold sum10 weighted10 at hi
      rw [hi]
      unfold w
      omega

theorem weightList (L : List ℕ) :
    2*(L.map w).sum = L.sum+9*(L.map (fun d => d%2)).sum := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons] at *
    have hd : 2*w d=d+9*(d%2) := by unfold w; omega
    omega

/-- Exact carry-free digit-sum identity for multiplication by five. -/
theorem sum_mul_five (n : ℕ) :
    2*sum10 (5*n) = sum10 n + 9*odd10 n := by
  have h := digitCarry n 0 (by decide)
  simp only [Nat.add_zero] at h
  rw [h]
  exact weightList (Nat.digits 10 n)

theorem sum_drop_iff (n : ℕ) :
    sum10 (5*n)<sum10 n ↔ 9*odd10 n<sum10 n := by
  have h := sum_mul_five n
  omega

end FiveDigits
#print axioms FiveDigits.sum_drop_iff
