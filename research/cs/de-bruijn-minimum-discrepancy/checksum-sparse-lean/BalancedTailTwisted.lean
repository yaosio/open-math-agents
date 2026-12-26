import BalancedTailSparse
import Mathlib.Tactic
namespace BalancedTailTwisted
open BalancedTail BalancedTailSparse GenericFree
set_option maxHeartbeats 0

def differ (xs:List Int):List Int:=List.zipWith (·-·) xs xs.tail
def nonzero (xs:List Int):Nat:=(xs.filter (fun a=>a≠0)).length
def twisted (head:Int) (xs:List Int):List Int:=
    ((head::xs).getLastD 0-head-1)::differ (head::xs)

theorem nonzero_cons (x:Int) (xs:List Int):
    nonzero (x::xs)=(if x=0 then 0 else 1)+nonzero xs:=by
  by_cases H:x=0 <;> simp [nonzero,H,add_comm]

theorem differ_eq (xs:List Int):nonzero (differ xs)=changes xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    cases xs with
    | nil=>rfl
    | cons y ys=>
      have E:differ (x::y::ys)=(x-y)::differ (y::ys):=rfl
      rw [E,nonzero_cons,ih]
      by_cases H:x=y
      · subst y;simp [changes]
      · have H0:x-y≠0:=sub_ne_zero.mpr H
        simp [changes,H,H0]
/-- Actual integer twisted-difference list of a mean-one bounded-range
word with no free head has at most six nonzero entries. -/
theorem sparse_twisted {head:Int} {xs:List Int}
    (hh:-1≤head∧head≤3) (mean:head+xs.sum=xs.length+1)
    (range:∀x∈xs,∀y∈xs,-3≤x-y∧x-y≤3)
    (no:∀b:Fin 5,¬Free (Fin.cons b (tailword xs))):nonzero (twisted head xs)≤6:=by
  have H:=bounded_changes hh mean range no
  have E:nonzero (differ (head::xs))≤changes xs+1:=by
    rw [differ_eq]
    cases xs with
    | nil=>simp [changes]
    | cons a as=>simp only [changes];split <;> omega
  rw [twisted,nonzero_cons]
  split <;> omega

end BalancedTailTwisted
#print axioms BalancedTailTwisted.sparse_twisted
