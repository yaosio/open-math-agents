import Mathlib.Data.Int.Basic
import Mathlib.Tactic

namespace GridCount

/-- Gaps between four strictly ordered points. Each Boolean denotes one AP. -/
def apCount (u v w : ℕ) : ℕ :=
  (if u = v then 1 else 0) + (if v = w then 1 else 0) +
  (if u = v+w then 1 else 0) + (if u+v = w then 1 else 0)

theorem two_aps {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    apCount u v w = 2 ↔
      (u = v ∧ v = w) ∨ (u = v ∧ w = 2*u) ∨ (v = w ∧ u = 2*v) := by
  unfold apCount
  split_ifs <;> omega

theorem at_most_two {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    apCount u v w ≤ 2 := by
  unfold apCount
  split_ifs <;> omega

/-- Twenty-four times the OEIS closed-form count, in a factored periodic form. -/
def scaled (n : ℕ) : ℤ :=
  let x : ℤ := n
  x^8-6*x^6-12*x^5+35*x^4+56*x^3-150*x^2 +
    (if n%3 = 0 then 0 else 16*x) +
    (if n%4 = 2 then 48*x else 0) +
    (if n%2 = 1 then -12*x^3+72*x else 0)

def poly (x : ℤ) : ℤ :=
  x^8-6*x^6-12*x^5+35*x^4+56*x^3-150*x^2

/-- Signed recurrence operator written in forward-shift form. -/
def recurrence (f : ℕ → ℤ) (m : ℕ) : ℤ :=
  f (m+21) - 3*f (m+20) + f (m+19) + 3*f (m+18) -
  f (m+17) + 3*f (m+16) - 8*f (m+15) +
  2*f (m+13) + 2*f (m+12) + 10*f (m+11) -
  10*f (m+10) - 2*f (m+9) - 2*f (m+8) +
  8*f (m+6) - 3*f (m+5) + f (m+4) - 3*f (m+3) -
  f (m+2) + 3*f (m+1) - f m

theorem recurrence_add (f g : ℕ → ℤ) (m : ℕ) :
    recurrence (fun n => f n + g n) m = recurrence f m + recurrence g m := by
  unfold recurrence; ring

theorem poly_recurrence (m : ℕ) : recurrence (fun n => poly n) m = 0 := by
  simp only [recurrence, poly, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem periodic3_recurrence (m : ℕ) :
    recurrence (fun n => if n%3 = 0 then 0 else 16*(n:ℤ)) m = 0 := by
  unfold recurrence
  have h : m%3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases hq : m%3 <;>
    simp only [Nat.add_mod m, Nat.reduceMod, hq, Nat.cast_add, Nat.cast_ofNat]
  all_goals norm_num <;> ring

theorem periodic4_recurrence (m : ℕ) :
    recurrence (fun n => if n%4 = 2 then 48*(n:ℤ) else 0) m = 0 := by
  unfold recurrence
  have h : m%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hq : m%4 <;>
    simp only [Nat.add_mod m, Nat.reduceMod, hq, Nat.cast_add, Nat.cast_ofNat]
  all_goals norm_num <;> ring

theorem periodic2_recurrence (m : ℕ) :
    recurrence (fun n => if n%2 = 1 then -12*(n:ℤ)^3+72*(n:ℤ) else 0) m = 0 := by
  unfold recurrence
  have h : m%2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases hq : m%2 <;>
    simp only [Nat.add_mod m, Nat.reduceMod, hq, Nat.cast_add, Nat.cast_ofNat]
  all_goals norm_num <;> ring

theorem scaled_recurrence (m : ℕ) : recurrence scaled m = 0 := by
  change recurrence (fun n => ((poly n + (if n%3 = 0 then 0 else 16*(n:ℤ))) +
    (if n%4 = 2 then 48*(n:ℤ) else 0)) +
    (if n%2 = 1 then -12*(n:ℤ)^3+72*(n:ℤ) else 0)) m = 0
  rw [recurrence_add, recurrence_add, recurrence_add,
    poly_recurrence, periodic3_recurrence, periodic4_recurrence, periodic2_recurrence]
  norm_num

/-- Twice the number of positive-step patterns of span d t. -/
def twiceSum (n d : ℕ) : ℤ :=
  let q : ℤ := ((n/d : ℕ) : ℤ)
  2*q*n - d*q*(q+1)

def countedScaled (n : ℕ) : ℤ :=
  let x : ℤ := n
  x^2*(x^2-1)*(x^2-2)*(x^2-3) -
    24*x*(twiceSum n 2*(x^2-3)-twiceSum n 3-2*twiceSum n 4)

theorem counted_scaled (n : ℕ) : countedScaled n = scaled n := by
  have hh : n % 12 < 12 := Nat.mod_lt _ (by decide)
  interval_cases h : n%12 <;>
    have h0 : n = 12*(n/12) + n%12 := by omega
  all_goals
    have h2 : n/2 = 6*(n/12) + (n%12)/2 := by omega
    have h3 : n/3 = 4*(n/12) + (n%12)/3 := by omega
    have h4 : n/4 = 3*(n/12) + (n%12)/4 := by omega
    have r2 : n%2 = (n%12)%2 := by omega
    have r3 : n%3 = (n%12)%3 := by omega
    have r4 : n%4 = (n%12)%4 := by omega
    simp only [countedScaled, scaled, twiceSum]
    rw [h2,h3,h4,r2,r3,r4,h]
    rw [h] at h0
    generalize hq : n/12 = q at *
    rw [h0]
    norm_num <;> ring

#print axioms counted_scaled
#print axioms two_aps
#print axioms at_most_two
#print axioms scaled_recurrence
end GridCount
