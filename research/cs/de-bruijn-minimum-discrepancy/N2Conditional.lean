import N2Assembly
import SmallWords
namespace N2Conditional
open N2Assembly

-- This is the exact order-two branch, conditional on the ONE remaining
-- infinite construction (compatible system at twice an odd order >=7).
theorem orderTwo (remaining : ∀ u, 7≤u → u%2=1 → Good u → Comp (2*u)) :
    ∀ k, 2≤k → k≠3 → k≠4 →
      ∃ w:Nat→Fin k, N2Block.IsDeBruijn 2 k w ∧
      ∀ s L (a b:Fin k), L≤k^2 → N2Block.occ w a s L ≤ N2Block.occ w b s L+2 := by
  intro k hk h3 h4
  by_cases h2:k=2
  · subst k
    exact ⟨SmallWords.w2,SmallWords.two⟩
  · by_cases h5:k=5
    · subst k
      exact ⟨SmallWords.w5,SmallWords.five⟩
    · exact all_n2_large remaining k (by omega)
end N2Conditional
#print axioms N2Conditional.orderTwo
