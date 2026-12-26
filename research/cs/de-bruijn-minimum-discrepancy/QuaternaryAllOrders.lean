import QuaternaryAllReach
import ChunkedDB3
import ChunkedDB4
import ChunkedDB5
import ChunkedDB6
import ChunkedDB7
import FastDB8Finish
import Mathlib.Tactic.IntervalCases
namespace QuaternaryAllOrders
open N2Block
set_option maxHeartbeats 0

theorem all_orders (n:Nat) (hn:3≤n) :
    ∃ w:Nat→Fin 4,IsDeBruijn n 4 w ∧
      ∀ s L (a b:Fin 4),L≤4^n → occ w a s L≤occ w b s L+n := by
  by_cases H:9≤n
  · exact QuaternaryAllReach.result_large H
  · interval_cases n
    · exact ChunkedDB3.certified
    · exact ChunkedDB4.certified
    · exact ChunkedDB5.certified
    · exact ChunkedDB6.certified
    · exact ChunkedDB7.certified
    · exact FastDB8.certified
end QuaternaryAllOrders
#print axioms QuaternaryAllOrders.all_orders
