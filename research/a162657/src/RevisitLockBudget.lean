import RevisitLockRemainder
namespace RevisitLockBudget
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 9000000

theorem remain_v {a Z r:ℕ} (ha:0<a) (hZ:0<Z):
    v r (a/Nat.gcd a Z)=v r a-v r Z:=by
  unfold v
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd ha.ne' hZ.ne']
  change a.factorization r - min (a.factorization r) (Z.factorization r)=a.factorization r-Z.factorization r
  omega

theorem remain_pos {a Z:ℕ} (ha:0<a):0<a/Nat.gcd a Z:=by
  exact Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ ha)

/-- The locked fractions of all rows can be charged disjointly
against the paid denominator surplus. The bound couples all
rows at once and has no restriction on support size. -/
theorem product_lock_budget {n m Z:ℕ} (hn:0<n) (hm:0<m) (hZ:0<Z)
    (S:Finset ℕ) (A:ℕ→ℕ) (hA:∀p∈S,0<A p)
    (hEq:n*(∏p∈S,A p)=m*Z):
    (∏p∈S,A p/Nat.gcd (A p) Z)∣m/Nat.gcd m n:=by
  have hRemain:∀p∈S,0<A p/Nat.gcd (A p) Z:=fun p hp=>remain_pos (hA p hp)
  have hProd:0<∏p∈S,A p:=prod_pos hA
  apply (Nat.factorization_le_iff_dvd (prod_pos hRemain).ne' (remain_pos hm).ne').mp
  intro r
  change v r (∏p∈S,A p/Nat.gcd (A p) Z)≤v r (m/Nat.gcd m n)
  rw [remain_v hm hn]
  have hV:=congrArg (v r) hEq
  rw [v_mul hn hProd,v_mul hm hZ] at hV
  unfold v at hV ⊢
  rw [Nat.factorization_prod_apply (fun p hp=>(hA p hp).ne')] at hV
  rw [Nat.factorization_prod_apply (fun p hp=>(hRemain p hp).ne')]
  have hSum:∑p∈S,(A p/Nat.gcd (A p) Z).factorization r =
      ∑p∈S,((A p).factorization r-Z.factorization r):=by
    apply sum_congr rfl
    intro p hp
    exact remain_v (hA p hp) hZ
  rw [hSum]
  have hT:∀U:Finset ℕ, ∑p∈U,((A p).factorization r-Z.factorization r) ≤
      (∑p∈U,(A p).factorization r)-Z.factorization r:=by
    intro U
    induction U using Finset.induction_on with
    | empty=>simp
    | @insert p U hp ih=>
      rw [sum_insert hp,sum_insert hp]
      omega
  have hBound:=hT S
  omega

#print axioms product_lock_budget
end RevisitLockBudget
