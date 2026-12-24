import RevisitReversibleWalk
namespace RevisitFiniteComponent
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 9000000

/-- Reversible reachability is a genuinely finite graph problem,
not an unbounded search over auxiliary primes or temporary rows. -/
theorem vertex_bound {n m Z:ℕ} (hn:0<n) (h:Reach n m Z):
    m≤((4*n^2)^2)^(4*n^2+1)∧Z≤4*n^2:=by
  obtain ⟨hm,hZ,hEq,hB,hS⟩:=invariant hn h
  have hP:=power_bound hn h
  let C:=4*n^2
  have hSub:m.primeFactors⊆range (C+1):=by
    intro p hp
    exact mem_range.mpr (by have hh:=hS p hp;unfold C;omega)
  have hCard:m.primeFactors.card≤C+1:=by simpa using card_le_card hSub
  refine ⟨?_,hB⟩
  calc
    m=∏p∈m.primeFactors,p^(v p m):=Nat.prod_primeFactors_pow_factorization hm.ne'
    _≤∏_p∈m.primeFactors,C^2:=prod_le_prod' fun p hp=>hP p (Nat.mem_primeFactors.mp hp).1
    _=(C^2)^m.primeFactors.card:=prod_const _
    _≤(C^2)^(C+1):=Nat.pow_le_pow_right (by unfold C;positivity) hCard

/-- All vertices of the component lie in one explicit finite set.
Reach remains defined as exact paid transitions, with no claim
that a vertex with gcd(n,Z)=1 always exists. -/
theorem finite_reachable {n:ℕ} (hn:0<n):
    Set.Finite {s:ℕ×ℕ | Reach n s.1 s.2}:=by
  let C:=4*n^2
  let S:Finset (ℕ×ℕ):=(range ((C^2)^(C+1)+1)).product (range (C+1))
  apply S.finite_toSet.subset
  intro s h
  obtain ⟨hM,hZ⟩:=vertex_bound hn h
  exact mem_product.mpr ⟨mem_range.mpr (by unfold C;omega),mem_range.mpr (by unfold C;omega)⟩

#print axioms vertex_bound
#print axioms finite_reachable
end RevisitFiniteComponent
