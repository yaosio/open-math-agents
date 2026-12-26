import BalancedTailTwisted
import CenteredChecksum
import Mathlib.Tactic
namespace BalancedChecksum
open BalancedTailTwisted CenteredChecksum
set_option maxHeartbeats 0

theorem differ_sum (head:Int) (xs:List Int):
    (differ (head::xs)).sum=head-(head::xs).getLastD 0:=by
  induction xs generalizing head with
  | nil=>simp [differ]
  | cons x xs ih=>
    have E:differ (head::x::xs)=(head-x)::differ (x::xs):=rfl
    rw [E,List.sum_cons,ih x]
    have H:(head::x::xs).getLastD 0=(x::xs).getLastD 0:=by simp
    rw [H];ring

theorem weighted_twisted (head:Int) (xs:List Int):
    weighted (twisted head xs)=head+xs.sum-(xs.length+1:Int)*(head::xs).getLastD 0:=by
  induction xs generalizing head with
  | nil=>simp [twisted,weighted,differ]
  | cons x xs ih=>
    have E:differ (head::x::xs)=(head-x)::differ (x::xs):=rfl
    have H:(head::x::xs).getLastD 0=(x::xs).getLastD 0:=by simp
    have T:=ih x
    simp only [twisted,weighted] at T
    unfold twisted
    rw [E,weighted,weighted,List.sum_cons,differ_sum x xs,H]
    rw [differ_sum x xs] at T
    rw [List.sum_cons,List.length_cons]
    push_cast
    linarith [T]

theorem zero_checksum_means_integer (head:Int) (xs:List Int)
    (hz:weighted (twisted head xs)%(xs.length+1:Int)=0):
    (head+xs.sum)%(xs.length+1:Int)=0:=by
  rw [weighted_twisted] at hz
  have E:head+xs.sum-(xs.length+1:Int)*(head::xs).getLastD 0=
      head+xs.sum+(xs.length+1:Int)*(-(head::xs).getLastD 0):=by ring
  rw [E,Int.add_mul_emod_self_left] at hz
  exact hz
end BalancedChecksum
#print axioms BalancedChecksum.zero_checksum_means_integer
