import DBRemainingSix
import FastFive7Finish
namespace DBRemainingSeven
open DBRemaining

theorem completed (n k : Nat) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (he1 : ¬ (n = 2 ∧ k = 3)) (he2 : ¬ (n = 2 ∧ k = 4))
    (h : n = 2 ∨ k ≤ 4 ∨ (n = 3 ∧ k ≤ 7) ∨
      (4 ≤ n ∧ n ≤ 7 ∧ k = 5)) : Target n k := by
  by_cases H : n = 7 ∧ k = 5
  · rcases H with ⟨rfl,rfl⟩
    exact FastFive7.certified
  · apply DBRemainingSix.completed n k hn hk he1 he2
    omega

theorem H4_from_remaining
    (higher : ∀ n k, 8 ≤ n → 5 ≤ k → Target n k)
    (orderSeven : ∀ k, 6 ≤ k → Target 7 k)
    (orderSix : ∀ k, 6 ≤ k → Target 6 k)
    (orderFive : ∀ k, 6 ≤ k → Target 5 k)
    (orderFour : ∀ k, 6 ≤ k → Target 4 k)
    (orderThree : ∀ k, 8 ≤ k → Target 3 k) :
    ∀ n k, 3 ≤ n → 4 ≤ k → Target n k := by
  intro n k hn hk
  apply DBRemainingSix.H4_from_remaining ?_ orderSix orderFive orderFour orderThree n k hn hk
  intro a b ha hb
  by_cases H : a = 7
  · subst a
    by_cases K : b = 5
    · subst b
      exact FastFive7.certified
    · exact orderSeven b (by omega)
  · exact higher a b (by omega) hb
end DBRemainingSeven
#print axioms DBRemainingSeven.completed
#print axioms DBRemainingSeven.H4_from_remaining
