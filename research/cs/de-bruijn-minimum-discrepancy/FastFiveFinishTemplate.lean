import FastFive7Checks
namespace FastFive7
open ChunkedRange FastWindowFive FastWindowCheckFive FastBalanceFive

theorem certified_from_checks
    (hInv : checkRange inverse 0 78125 = true)
    (hBal : checkRange balance 0 625 = true) :
    ∃ f : Nat → Fin 5, N2Block.IsDeBruijn 7 5 f ∧
      ∀ s L (a b : Fin 5), L ≤ 5^7 →
        N2Block.occ f a s L ≤ N2Block.occ f b s L + 7 := by
  refine ⟨letter5 w 625, ?_, ?_⟩
  · apply db_of_inverse (by decide : 7≤125) (by decide : 125*625=5^7)
    intro i
    simpa [inverse] using checkRange_sound inverse 0 78125 hInv i
  · intro s L a b _
    exact balance_of_blocks (by decide : 0<625)
      (fun i=>by simpa [balance] using checkRange_sound balance 0 625 hBal i) s L a b
#print axioms FastFive7.certified_from_checks
end FastFive7
