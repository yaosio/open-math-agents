import Mathlib.Tactic
namespace GenericReservoirStar
variable {α:Type*} [DecidableEq α]

def token (a b:α):Int:=if a=b then 1 else 0
def star (anchor depth a:α):Int:=1+token a anchor-token a depth

theorem token_sum (S:Finset α) (a:α):
    (∑ x∈S,token x a)=(if a∈S then 1 else 0) := by
  classical
  simp [token,Finset.sum_ite_eq',eq_comm]

theorem star_sum (S:Finset α) (anchor depth:α):
    (∑ x∈S,star anchor depth x)=(S.card:Int)+
      (if anchor∈S then 1 else 0)-(if depth∈S then 1 else 0):=by
  simp only [star,Finset.sum_sub_distrib,Finset.sum_add_distrib,token_sum,
    Finset.sum_const,nsmul_eq_mul,mul_one]

/-- The same single-token-transfer reservoir works on every finite
    alphabet, for any interval whose original histogram mass is at
    least one and whose complement also has mass at least one. -/
theorem interval_safe (S:Finset α) (h:α→Int) (n:Int)
    (hl:1≤∑ a∈S,h a) (hu:(∑ a∈S,h a)≤n-1) (anchor depth:α):
    (S.card:Int)≤∑ a∈S,(h a+star anchor depth a) ∧
    (∑ a∈S,(h a+star anchor depth a))≤n+S.card:=by
  rw [Finset.sum_add_distrib,star_sum]
  split <;> split <;> omega

theorem singleton_safe (h:α→Int) (n:Int) (a anchor depth:α)
    (hl:0≤h a) (hu:h a≤n-2):
    0≤h a+star anchor depth a ∧ h a+star anchor depth a≤n:=by
  unfold star token
  split <;> split <;> omega

theorem buffer_mass [Fintype α] (anchor depth:α):
    ∑ a,star anchor depth a=Fintype.card α:=by
  rw [star_sum];simp

theorem nonnegative (anchor depth a:α):0≤star anchor depth a:=by
  unfold star token
  split <;> split <;> omega
end GenericReservoirStar
#print axioms GenericReservoirStar.interval_safe
#print axioms GenericReservoirStar.buffer_mass
