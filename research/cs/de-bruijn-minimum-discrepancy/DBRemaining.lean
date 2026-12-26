import BinaryFinal
import N2Final
import TernaryComplete
import QuaternaryAllOrders
import FiniteDB3x5
import FiniteDB3x6
import PackedDB3x7
import Mathlib.Tactic.IntervalCases

namespace DBRemaining
open N2Block
set_option maxHeartbeats 0

def Target (n k:Nat):Prop :=
  ∃ w:Nat→Fin k,IsDeBruijn n k w ∧
    ∀ s L (a b:Fin k),L ≤ k^n → occ w a s L ≤ occ w b s L+n

/-- All locally verified cases, except the trivial order-one case already
removed by the original reduction. -/
theorem completed (n k:Nat) (hn:2≤n) (hk:2≤k)
    (he1:¬(n=2 ∧ k=3)) (he2:¬(n=2 ∧ k=4))
    (h:n=2 ∨ k≤4 ∨ (n=3 ∧ k≤7)):
    Target n k := by
  by_cases K:k=2
  · subst k
    exact BinaryFinal.H1 n hn
  by_cases N:n=2
  · subst n
    exact N2Final.H2 k (by omega)
  by_cases K3:k=3
  · subst k
    exact TernaryComplete.H3 n (by omega)
  by_cases K4:k=4
  · subst k
    exact QuaternaryAllOrders.all_orders n (by omega)
  have J:n=3∧5≤k∧k≤7:=by omega
  obtain ⟨rfl,h5,h7⟩:=J
  interval_cases k
  · exact ⟨FiniteDB3x5.word,FiniteDB3x5.result⟩
  · exact ⟨FiniteDB3x6.word,FiniteDB3x6.result⟩
  · exact PackedDB3x7.certified

/-- Remaining H4 split, using verified k=4 and n=3,k=5,6,7. -/
theorem H4_from_remaining
    (higher : ∀ n k,4≤n→5≤k→Target n k)
    (orderThree : ∀ k,8≤k→Target 3 k):
    ∀ n k,3≤n→4≤k→Target n k := by
  intro n k hn hk
  by_cases h:k=4
  · subst k
    exact QuaternaryAllOrders.all_orders n hn
  by_cases H:n=3
  · subst n
    by_cases h8:8≤k
    · exact orderThree k h8
    · exact completed 3 k (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact higher n k (by omega) (by omega)

end DBRemaining
#print axioms DBRemaining.completed
#print axioms DBRemaining.H4_from_remaining
