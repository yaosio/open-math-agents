import DBRemainingMore
import PackedDB5x5
namespace DBRemainingFive
open DBRemaining

theorem completed (n k : Nat) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (he1 : ¬ (n = 2 ∧ k = 3)) (he2 : ¬ (n = 2 ∧ k = 4))
    (h : n = 2 ∨ k ≤ 4 ∨ (n = 3 ∧ k ≤ 7) ∨
      (n = 4 ∧ k = 5) ∨ (n = 5 ∧ k = 5)) : Target n k := by
  by_cases H : n = 5 ∧ k = 5
  · rcases H with ⟨rfl,rfl⟩
    exact PackedDB5x5.certified
  · apply DBRemainingMore.completed n k hn hk he1 he2
    omega

theorem H4_from_remaining
    (higher : ∀ n k, 6 ≤ n → 5 ≤ k → Target n k)
    (orderFive : ∀ k, 6 ≤ k → Target 5 k)
    (orderFour : ∀ k, 6 ≤ k → Target 4 k)
    (orderThree : ∀ k, 8 ≤ k → Target 3 k) :
    ∀ n k, 3 ≤ n → 4 ≤ k → Target n k := by
  intro n k hn hk
  apply DBRemainingMore.H4_from_remaining ?_ orderFour orderThree n k hn hk
  intro a b ha hb
  by_cases H : a = 5
  · subst a
    by_cases K : b = 5
    · subst b
      exact PackedDB5x5.certified
    · exact orderFive b (by omega)
  · exact higher a b (by omega) hb
end DBRemainingFive
#print axioms DBRemainingFive.completed
#print axioms DBRemainingFive.H4_from_remaining
