import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace EvenBaseCarry

def digitSum (b n : ℕ) : ℕ := (Nat.digits b n).sum
def oddCount (b n : ℕ) : ℕ := ((Nat.digits b n).map (fun d => d % 2)).sum
def weight (h d : ℕ) : ℕ := h*(d%2)+d/2

def weightedSum (h n : ℕ) : ℕ := ((Nat.digits (2*h) n).map (weight h)).sum

theorem carry (h n c : ℕ) (hh : 0<h) (hc : c<h) :
    digitSum (2*h) (h*n+c) = weightedSum h n + c := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    have hb : 1<2*h := by omega
    by_cases hn : n=0
    · subst n
      unfold digitSum weightedSum
      simp only [Nat.mul_zero, zero_add, Nat.digits_zero, List.map_nil, List.sum_nil]
      by_cases hzero : c=0
      · simp [hzero]
      · rw [Nat.digits_of_lt (2*h) c hzero (by omega)]
        simp
    · have hp : 0<n := Nat.pos_of_ne_zero hn
      let d := n%(2*h)
      let q := n/(2*h)
      have hq : q<n := Nat.div_lt_self hp hb
      have hd : d<2*h := Nat.mod_lt _ (by omega)
      have hcarry : d/2<h := by omega
      have hdn : n=d+(2*h)*q := (Nat.mod_add_div n (2*h)).symm
      have hhalf : d=2*(d/2)+d%2 := by omega
      have he : h*n+c=(h*(d%2)+c)+(2*h)*(h*q+d/2) := by
        calc
          h*n+c=h*(d+(2*h)*q)+c := by rw [← hdn]
          _=h*(2*(d/2)+d%2+(2*h)*q)+c := by rw [← hhalf]
          _=_ := by ring
      have hlo : h*(d%2)+c<2*h := by
        have hd' : d%2=0 ∨ d%2=1 := by omega
        rcases hd' with h0|h1
        · rw [h0]; omega
        · rw [h1]; omega
      have hnz : h*(d%2)+c≠0 ∨ h*q+d/2≠0 := by
        by_contra! H
        have h0 : h*n+c=0 := by rw [he,H.1,H.2]; simp
        have h1 : 0<h*n := Nat.mul_pos hh hp
        omega
      unfold digitSum weightedSum
      rw [he,Nat.digits_add (2*h) hb _ _ hlo hnz,Nat.digits_def' hb hp]
      simp only [List.sum_cons,List.map_cons]
      change h*(d%2)+c+digitSum (2*h) (h*q+d/2) = weight h d + weightedSum h q + c
      rw [ih q hq (d/2) hcarry]
      unfold weight
      omega

theorem weightList (h : ℕ) (L : List ℕ) (hh : 0<h) :
    2*(L.map (weight h)).sum=L.sum+(2*h-1)*(L.map (fun d => d%2)).sum := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons]
    have hd : 2*weight h d=d+(2*h-1)*(d%2) := by
      unfold weight
      have hd' : d%2=0 ∨ d%2=1 := by omega
      rcases hd' with h0|h1
      · rw [h0]; omega
      · rw [h1]; omega
    rw [Nat.mul_add,Nat.mul_add,ih,hd]
    omega

/-- Multiplication by half an even base has completely local digit weights. -/
theorem sum_mul_half (h n : ℕ) (hh : 0<h) :
    2*digitSum (2*h) (h*n) = digitSum (2*h) n + (2*h-1)*oddCount (2*h) n := by
  have H := carry h n 0 hh hh
  simp only [Nat.add_zero] at H
  rw [H]
  exact weightList h (Nat.digits (2*h) n) hh

theorem sum_drop_iff (h n : ℕ) (hh : 0<h) :
    digitSum (2*h) (h*n)<digitSum (2*h) n ↔ (2*h-1)*oddCount (2*h) n<digitSum (2*h) n := by
  have H := sum_mul_half h n hh
  omega

end EvenBaseCarry
#print axioms EvenBaseCarry.sum_drop_iff
