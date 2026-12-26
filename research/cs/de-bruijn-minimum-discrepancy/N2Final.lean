import FactorBridge
import AstraCyclePartner

namespace N2Final
theorem orderTwo :
    ∀ k, 2 ≤ k → k ≠ 3 → k ≠ 4 →
      ∃ w:Nat → Fin k, N2Block.IsDeBruijn 2 k w ∧
      ∀ s L (a b:Fin k), L ≤ k^2 → N2Block.occ w a s L ≤ N2Block.occ w b s L+2 :=
  N2Conditional.orderTwo (FactorBridge.remaining even_perm_cycle_partner)

theorem H2 :
    ∀ k, 5 ≤ k →
      ∃ w:Nat → Fin k, N2Block.IsDeBruijn 2 k w ∧
      ∀ s L (a b:Fin k), L ≤ k^2 → N2Block.occ w a s L ≤ N2Block.occ w b s L+2 := by
  intro k hk
  exact orderTwo k (by omega) (by omega) (by omega)
end N2Final
#print axioms N2Final.orderTwo
#print axioms N2Final.H2
