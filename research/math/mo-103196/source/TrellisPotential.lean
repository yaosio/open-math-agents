import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Omega

namespace TrellisPotential

def finalState {S A : Type} (step : S → A → S) (s : S) : List A → S
  | [] => s
  | u :: us => finalState step (step s u) us

def pathCost {S A : Type} (step : S → A → S) (cost : S → A → ℕ) (s : S) : List A → ℕ
  | [] => 0
  | u :: us => cost s u + pathCost step cost (step s u) us

/-- An edgewise potential is a lower certificate for every finite path,
without any restriction on its length. -/
theorem potential_bound {S A : Type} (step : S → A → S) (cost : S → A → ℕ)
    (pot : S → ℕ) (valid : ∀ s u, pot s ≤ cost s u + pot (step s u))
    (s : S) (xs : List A) :
    pot s ≤ pathCost step cost s xs + pot (finalState step s xs) := by
  induction xs generalizing s with
  | nil => simp [pathCost, finalState]
  | cons u us ih =>
    calc
      pot s ≤ cost s u + pot (step s u) := valid s u
      _ ≤ cost s u + (pathCost step cost (step s u) us +
          pot (finalState step (step s u) us)) :=
        Nat.add_le_add_left (ih (step s u)) _
      _ = _ := by simp [pathCost, finalState, Nat.add_assoc]

private def wire (s : Fin 64) (u : Bool) : ℕ := 2 * s.val + (if u then 1 else 0)
def gsmStep (s : Fin 64) (u : Bool) : Fin 64 := Fin.ofNat 64 (wire s u)
private def parity (v mask : ℕ) : ℕ :=
  ((List.range 7).filter (fun i => v.testBit i && mask.testBit i)).length % 2
def gsmCost (s : Fin 64) (u : Bool) : ℕ :=
  parity (wire s u) 91 + parity (wire s u) 121 + parity (wire s u) 101
def gsmPot (s : Fin 64) : ℕ :=
  ([0,11,10,11,9,10,9,10,7,10,9,10,6,9,8,9,
    5,10,9,8,8,9,10,9,6,9,8,11,7,8,7,10,
    3,12,11,10,8,11,6,9,6,9,8,11,9,10,9,8,
    4,11,10,7,7,10,11,8,5,8,9,8,6,9,8,9] : List ℕ)[s.val]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem gsm_potential_valid :
    ∀ (s : Fin 64) (u : Bool), gsmPot s ≤ gsmCost s u + gsmPot (gsmStep s u) := by
  decide

theorem gsm_lower_bound (xs : List Bool)
    (ended : finalState gsmStep 0 (true :: xs) = 0) :
    14 ≤ pathCost gsmStep gsmCost 0 (true :: xs) := by
  have h := potential_bound gsmStep gsmCost gsmPot gsm_potential_valid (gsmStep 0 true) xs
  change finalState gsmStep (gsmStep 0 true) xs = 0 at ended
  rw [ended] at h
  have h₀ : gsmPot (0 : Fin 64) = 0 := by decide
  have h₁ : gsmPot (gsmStep 0 true) = 11 := by decide
  have hc : gsmCost 0 true = 3 := by decide
  rw [h₀, h₁, Nat.add_zero] at h
  change 14 ≤ gsmCost 0 true + pathCost gsmStep gsmCost (gsmStep 0 true) xs
  rw [hc]
  omega

theorem gsm_achieved :
    finalState gsmStep 0 [true,false,false,false,false,false,false] = 0 ∧
    pathCost gsmStep gsmCost 0 [true,false,false,false,false,false,false] = 14 := by
  decide

end TrellisPotential
