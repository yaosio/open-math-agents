import DBRemainingSeven
import FastLargeFive8Finish
namespace DBRemainingEight
open DBRemaining

theorem completed (n k : Nat) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (he1 : ¬ (n = 2 ∧ k = 3)) (he2 : ¬ (n = 2 ∧ k = 4))
    (h : n = 2 ∨ k ≤ 4 ∨ (n = 3 ∧ k ≤ 7) ∨
      (4 ≤ n ∧ n ≤ 8 ∧ k = 5)) : Target n k := by
  by_cases H : n = 8 ∧ k = 5
  · rcases H with ⟨rfl,rfl⟩
    exact FastLargeFive8.certified
  · apply DBRemainingSeven.completed n k hn hk he1 he2
    omega

theorem H4_from_remaining
    (higher : ∀ n k, 9 ≤ n → 5 ≤ k → Target n k)
    (orderEight : ∀ k, 6 ≤ k → Target 8 k)
    (orderSeven : ∀ k, 6 ≤ k → Target 7 k)
    (orderSix : ∀ k, 6 ≤ k → Target 6 k)
    (orderFive : ∀ k, 6 ≤ k → Target 5 k)
    (orderFour : ∀ k, 6 ≤ k → Target 4 k)
    (orderThree : ∀ k, 8 ≤ k → Target 3 k) :
    ∀ n k, 3 ≤ n → 4 ≤ k → Target n k := by
  intro n k hn hk
  apply DBRemainingSeven.H4_from_remaining ?_ orderSeven orderSix orderFive orderFour orderThree n k hn hk
  intro a b ha hb
  by_cases H : a = 8
  · subst a
    by_cases K : b = 5
    · subst b
      exact FastLargeFive8.certified
    · exact orderEight b (by omega)
  · exact higher a b (by omega) hb
end DBRemainingEight
#print axioms DBRemainingEight.completed
#print axioms DBRemainingEight.H4_from_remaining
