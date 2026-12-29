import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

namespace RainbowBalance

/-- Four signs are split 2–2 precisely when their sum vanishes. -/
theorem balance_identity (a b c d : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    8 * (if a + b + c + d = 0 then 1 else 0 : ℤ) =
      3 - (a*b + a*c + a*d + b*c + b*d + c*d) + 3*a*b*c*d := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num

/-- The adjacent AP4 product inequality (apply to two neighboring products). -/
theorem adjacent_product (a b : ℝ) (ha : -1 ≤ a) (hb : -1 ≤ b) :
    -1 - a*b ≤ a+b := by
  have hh := mul_nonneg (show 0 ≤ 1+a by linarith) (show 0 ≤ 1+b by linarith)
  linarith [show a*b = a*b by rfl]

end RainbowBalance

#print axioms RainbowBalance.balance_identity
#print axioms RainbowBalance.adjacent_product
