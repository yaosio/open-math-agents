import DBRemainingEight
import OrbitNineFinal
namespace DBRemainingNine
open DBRemaining
theorem completed (n k : Nat) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (he1 : ¬ (n = 2 ∧ k = 3)) (he2 : ¬ (n = 2 ∧ k = 4))
    (h : n = 2 ∨ k ≤ 4 ∨ (n = 3 ∧ k ≤ 7) ∨
      (4 ≤ n ∧ n ≤ 9 ∧ k = 5)) : Target n k := by
  by_cases H : n = 9 ∧ k = 5
  · rcases H with ⟨rfl,rfl⟩
    exact OrbitNineFinal.certified
  · apply DBRemainingEight.completed n k hn hk he1 he2
    omega

theorem H4_from_remaining
    (higher : ∀ n k, 10 ≤ n → 5 ≤ k → Target n k)
    (orderNine : ∀ k, 6 ≤ k → Target 9 k)
    (orderEight : ∀ k, 6 ≤ k → Target 8 k)
    (orderSeven : ∀ k, 6 ≤ k → Target 7 k)
    (orderSix : ∀ k, 6 ≤ k → Target 6 k)
    (orderFive : ∀ k, 6 ≤ k → Target 5 k)
    (orderFour : ∀ k, 6 ≤ k → Target 4 k)
    (orderThree : ∀ k, 8 ≤ k → Target 3 k) :
    ∀ n k, 3 ≤ n → 4 ≤ k → Target n k := by
  intro n k hn hk
  apply DBRemainingEight.H4_from_remaining ?_ orderEight orderSeven orderSix orderFive orderFour orderThree n k hn hk
  intro a b ha hb
  by_cases H : a = 9
  · subst a
    by_cases K : b = 5
    · subst b
      exact OrbitNineFinal.certified
    · exact orderNine b (by omega)
  · exact higher a b (by omega) hb
end DBRemainingNine
#print axioms DBRemainingNine.completed
#print axioms DBRemainingNine.H4_from_remaining
