import Mathlib.Tactic
namespace BalancedTail
set_option maxHeartbeats 0

def devs (xs:List Int):Nat:=(xs.filter (fun x=>x≠1)).length

theorem devs_below (xs:List Int) (h:∀ x∈xs,x≤1):
    (devs xs:Int)≤xs.length-xs.sum:=by
  induction xs with
  | nil=>simp [devs]
  | cons x xs ih=>
    have H:=h x (by simp)
    have IH:=ih (fun y hy=>h y (by simp [hy]))
    by_cases X:x=1 <;> simp [devs,X] at IH ⊢ <;> omega

theorem devs_above (xs:List Int) (h:∀ x∈xs,1≤x):
    (devs xs:Int)≤xs.sum-xs.length:=by
  induction xs with
  | nil=>simp [devs]
  | cons x xs ih=>
    have H:=h x (by simp)
    have IH:=ih (fun y hy=>h y (by simp [hy]))
    by_cases X:x=1 <;> simp [devs,X] at IH ⊢ <;> omega

/-- A mean-one integer word with head in [-1,3] and tail using
only two consecutive integer values has at most two tail deviations
from 1. This handles the adjacent-pair exception in the head-repair
classification. -/
theorem adjacent_tail (head: Int) (xs:List Int) (a:Int)
    (hhead:-1≤head∧head≤3) (hmean:head+xs.sum=xs.length+1)
    (hs:∀x∈xs,x=a∨x=a+1):devs xs≤2:=by
  by_cases H:a≤0
  · have E:=devs_below xs (fun x hx=>by rcases hs x hx with rfl|rfl <;> omega)
    omega
  · have E:=devs_above xs (fun x hx=>by rcases hs x hx with rfl|rfl <;> omega)
    omega

def changes : List Int→Nat
| []=>0
| [_]=>0
| x::y::ys=>(if x≠y then 1 else 0)+changes (y::ys)

def firstDev : List Int→Nat
| []=>0
| x::_=>if x≠1 then 1 else 0

theorem changes_bound (xs:List Int):
    changes xs+firstDev xs≤2*devs xs:=by
  induction xs with
  | nil=>simp [changes,firstDev,devs]
  | cons x xs ih=>
    cases xs with
    | nil=>by_cases X:x=1 <;> simp [changes,firstDev,devs,X]
    | cons y ys=>
      by_cases X:x=1 <;> by_cases Y:y=1 <;> by_cases E:x=y <;>
        simp [changes,firstDev,devs,X,Y,E,eq_comm] at ih ⊢ <;> omega

theorem adjacent_changes (head:Int) (xs:List Int) (a:Int)
    (hhead:-1≤head∧head≤3) (hmean:head+xs.sum=xs.length+1)
    (hs:∀x∈xs,x=a∨x=a+1):changes xs≤4:=by
  have H:=adjacent_tail head xs a hhead hmean hs
  have E:=changes_bound xs
  omega
end BalancedTail
#print axioms BalancedTail.adjacent_changes
