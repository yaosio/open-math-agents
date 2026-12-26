import DBRemainingFive
import PackedDB6x5
namespace DBRemainingSix
open DBRemaining

theorem completed (n k : Nat) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (he1 : ¬ (n = 2 ∧ k = 3)) (he2 : ¬ (n = 2 ∧ k = 4))
    (h : n = 2 ∨ k ≤ 4 ∨ (n = 3 ∧ k ≤ 7) ∨
      (4 ≤ n ∧ n ≤ 6 ∧ k = 5)) : Target n k := by
  by_cases H : n = 6 ∧ k = 5
  · rcases H with ⟨rfl,rfl⟩
    exact PackedDB6x5.certified
  · apply DBRemainingFive.completed n k hn hk he1 he2
    omega

theorem H4_from_remaining
    (higher : ∀ n k, 7 ≤ n → 5 ≤ k → Target n k)
    (orderSix : ∀ k, 6 ≤ k → Target 6 k)
    (orderFive : ∀ k, 6 ≤ k → Target 5 k)
    (orderFour : ∀ k, 6 ≤ k → Target 4 k)
    (orderThree : ∀ k, 8 ≤ k → Target 3 k) :
    ∀ n k, 3 ≤ n → 4 ≤ k → Target n k := by
  intro n k hn hk
  apply DBRemainingFive.H4_from_remaining ?_ orderFive orderFour orderThree n k hn hk
  intro a b ha hb
  by_cases H : a = 6
  · subst a
    by_cases K : b = 5
    · subst b
      exact PackedDB6x5.certified
    · exact orderSix b (by omega)
  · exact higher a b (by omega) hb
end DBRemainingSix
#print axioms DBRemainingSix.completed
#print axioms DBRemainingSix.H4_from_remaining
