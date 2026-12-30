-- A reusable seven-point configuration requires at least four descending
-- colors. Works under arbitrary positive integral axis scalings.
import MixedPairs
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith

namespace ChessboardCore
open ChessboardMixed

theorem four_distinct_impossible {a b c d : Fin 3}
    (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) : False := by
  have hab' : a.val≠b.val := fun e=>hab (Fin.ext e)
  have hac' : a.val≠c.val := fun e=>hac (Fin.ext e)
  have had' : a.val≠d.val := fun e=>had (Fin.ext e)
  have hbc' : b.val≠c.val := fun e=>hbc (Fin.ext e)
  have hbd' : b.val≠d.val := fun e=>hbd (Fin.ext e)
  have hcd' : c.val≠d.val := fun e=>hcd (Fin.ext e)
  omega

theorem anchored_seven {α : Type*} (c : α→Fin 3)
    {a₀ a₁ a₂ b₀ b₁ b₂ b₃ : α}
    (ha01 : c a₀≠c a₁) (ha02 : c a₀≠c a₂) (ha12 : c a₁≠c a₂)
    (hb0a1 : c b₀≠c a₁) (hb0a2 : c b₀≠c a₂)
    (hb02 : c b₀≠c b₂) (hb03 : c b₀≠c b₃)
    (hb12 : c b₁≠c b₂) (hb13 : c b₁≠c b₃) (hb23 : c b₂≠c b₃)
    (hbad : c b₀=c a₀ → c b₀≠c b₁) : False := by
  have he : c b₀=c a₀ := by
    by_contra h
    exact four_distinct_impossible ha01 ha02 (Ne.symm h) ha12 (Ne.symm hb0a1) (Ne.symm hb0a2)
  exact four_distinct_impossible (hbad he) hb02 hb03 hb12 hb13 hb23

/-- An explicit scaled seven-point obstruction. The color axioms are
necessary for a cover by descending affine line strips. -/
theorem scaled_seven_impossible (c : Pt→Fin 3) (a b : ℤ)
    (ha : 1≤a) (hb : 1≤b)
    (hcomp : ∀ p q : Pt, 0<sgn p q → c p≠c q)
    (hbad : ∀ p q r : Pt, Bad p q r → c p=c q → c p≠c r) :
    False := by
  let a₀ : Pt := (0,2*b)
  let a₁ : Pt := (2*a,3*b)
  let a₂ : Pt := (3*a,4*b)
  let b₀ : Pt := (a,0)
  let b₁ : Pt := (4*a,0)
  let b₂ : Pt := (5*a,b)
  let b₃ : Pt := (6*a,2*b)
  have hpos : 0<a*b := mul_pos (by omega) (by omega)
  have hA01 : 0<sgn a₀ a₁ := by dsimp [a₀,a₁,sgn]; nlinarith
  have hA02 : 0<sgn a₀ a₂ := by dsimp [a₀,a₂,sgn]; nlinarith
  have hA12 : 0<sgn a₁ a₂ := by dsimp [a₁,a₂,sgn]; nlinarith
  have hB0A1 : 0<sgn b₀ a₁ := by dsimp [b₀,a₁,sgn]; nlinarith
  have hB0A2 : 0<sgn b₀ a₂ := by dsimp [b₀,a₂,sgn]; nlinarith
  have hB02 : 0<sgn b₀ b₂ := by dsimp [b₀,b₂,sgn]; nlinarith
  have hB03 : 0<sgn b₀ b₃ := by dsimp [b₀,b₃,sgn]; nlinarith
  have hB12 : 0<sgn b₁ b₂ := by dsimp [b₁,b₂,sgn]; nlinarith
  have hB13 : 0<sgn b₁ b₃ := by dsimp [b₁,b₃,sgn]; nlinarith
  have hB23 : 0<sgn b₂ b₃ := by dsimp [b₂,b₃,sgn]; nlinarith
  have htri : Bad b₀ a₀ b₁ := by
    have h1 : 0≤a := by omega
    have h2 : 0≤b := by omega
    have h3 : 4*a≤4*a*b := by nlinarith [mul_nonneg h1 (show 0≤b-1 by omega)]
    have h4 : 2*b≤2*a*b := by nlinarith [mul_nonneg h2 (show 0≤a-1 by omega)]
    have hdet : det b₀ a₀ b₁=-(6*a*b) := by dsimp [b₀,a₀,b₁,det];ring
    have hd1 : dist b₀ a₀=a+2*b := by
      dsimp [b₀,a₀,dist]
      rw [zero_sub,abs_neg,abs_of_nonneg h1,sub_zero,abs_of_nonneg (by omega : 0≤2*b)]
    have hd2 : dist b₀ b₁=3*a := by
      dsimp [b₀,b₁,dist]
      rw [show 4*a-a=3*a by ring,abs_of_nonneg (by omega : 0≤3*a),abs_zero,add_zero]
    have hd3 : dist a₀ b₁=4*a+2*b := by
      dsimp [a₀,b₁,dist]
      rw [sub_zero,abs_of_nonneg (by omega : 0≤4*a),zero_sub,abs_neg,abs_of_nonneg (by omega : 0≤2*b)]
    unfold Bad
    rw [hdet,abs_neg,abs_of_pos (by nlinarith [hpos] : 0<6*a*b),hd1,hd2,hd3]
    exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩
  exact anchored_seven c (hcomp _ _ hA01) (hcomp _ _ hA02) (hcomp _ _ hA12)
    (hcomp _ _ hB0A1) (hcomp _ _ hB0A2) (hcomp _ _ hB02) (hcomp _ _ hB03)
    (hcomp _ _ hB12) (hcomp _ _ hB13) (hcomp _ _ hB23)
    (hbad _ _ _ htri)

end ChessboardCore
#print axioms ChessboardCore.scaled_seven_impossible
