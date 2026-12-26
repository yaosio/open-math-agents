import DBRemaining
import PackedDB4x5
namespace DBRemainingMore
open DBRemaining

theorem completed (n k:Nat) (hn:2≤n) (hk:2≤k)
    (he1:¬(n=2 ∧ k=3)) (he2:¬(n=2 ∧ k=4))
    (h:n=2 ∨ k≤4 ∨ (n=3 ∧ k≤7) ∨ (n=4 ∧ k=5)):
    Target n k := by
  by_cases H:n=4∧k=5
  · rcases H with ⟨rfl,rfl⟩
    exact PackedDB4x5.certified
  · apply DBRemaining.completed n k hn hk he1 he2
    omega

theorem H4_from_remaining
    (higher : ∀ n k,5≤n→5≤k→Target n k)
    (orderFour : ∀ k,6≤k→Target 4 k)
    (orderThree : ∀ k,8≤k→Target 3 k):
    ∀ n k,3≤n→4≤k→Target n k := by
  intro n k hn hk
  by_cases K:k=4
  · subst k
    exact QuaternaryAllOrders.all_orders n hn
  by_cases N:n=3
  · subst n
    by_cases K8:8≤k
    · exact orderThree k K8
    · exact completed 3 k (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases N4:n=4
  · subst n
    by_cases K6:6≤k
    · exact orderFour k K6
    · exact completed 4 k (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact higher n k (by omega) (by omega)
end DBRemainingMore
#print axioms DBRemainingMore.completed
#print axioms DBRemainingMore.H4_from_remaining
