import DescendingMass
namespace DescendingLogBudget
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 9000000

theorem geom_lt {q:ℕ} (hq:1<q) (n:ℕ):G q n<q^n:=by
  induction n with
  | zero=>simp [G]
  | succ n ih=>
    change (∑i∈Finset.range (n+1),q^i)<q^(n+1)
    rw [Finset.sum_range_succ,pow_succ]
    change G q n+q^n<q^n*q
    have hh:=Nat.mul_le_mul_left (q^n) (show 2≤q by omega)
    omega

theorem log_powprod {S:Finset ℕ} (hS:PrimeSet S) (e:ℕ→ℕ):
    Real.log (PowProd S e:ℝ)=∑p∈S,(e p:ℝ)*Real.log (p:ℝ) := by
  unfold PowProd
  rw [Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [Real.log_prod (fun p hp=>pow_ne_zero _ (by exact_mod_cast (hS p hp).ne_zero))]
  simp [Real.log_pow]

/-- The sum of logarithmic charges on any finite prime subset is
bounded by the logarithm of the divisor-sum row itself. -/
theorem valuation_log_bound {S:Finset ℕ} (hS:PrimeSet S) {m:ℕ} (hm:0<m):
    (∑p∈S,(v p m:ℝ)*Real.log (p:ℝ))≤Real.log (m:ℝ) := by
  let R:=PowProd S (fun p=>v p m)
  have hR:0<R:=pow_prod_pos hS _
  have hd:R∣m:=by
    apply (Nat.factorization_le_iff_dvd hR.ne' hm.ne').mp
    intro p
    change v p R≤v p m
    unfold R
    rw [powprod_v hS]
    split <;> omega
  rw [←log_powprod hS (fun p=>v p m)]
  apply Real.log_le_log
  · exact_mod_cast hR
  · exact_mod_cast Nat.le_of_dvd hm hd

/-- Logarithmic exponent mass in a descending geometric ledger
is at most the rank-weighted input mass, including any fixed
auxiliary coupon charges in the input vector b. -/
theorem row_budget {S:Finset ℕ} (hS:PrimeSet S) (b e:ℕ→ℕ)
    (hEq:∀p∈S,e p=b p+∑q∈S.filter (fun q=>p<q),v p (G q (e q+1))):
    (∑p∈S,(e p+1:ℝ)*Real.log (p:ℝ))≤
      ∑p∈S,((S.filter (fun r=>r≤p)).card:ℝ)*((b p+1:ℝ)*Real.log (p:ℝ)) := by
  classical
  let A:=fun p:ℕ=>(e p+1:ℝ)*Real.log (p:ℝ)
  let I:=fun p:ℕ=>(b p+1:ℝ)*Real.log (p:ℝ)
  let c:=fun q p:ℕ=>(v p (G q (e q+1)):ℝ)*Real.log (p:ℝ)
  have hI:∀p∈S,0≤I p:=by
    intro p hp
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (hS p hp).one_lt.le))
  have hC:∀q∈S,∀p∈S,0≤c q p:=by
    intro q hq p hp
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (hS p hp).one_lt.le))
  have hE:∀p∈S,A p=I p+∑q∈S,if p<q then c q p else 0:=by
    intro p hp
    unfold A I c
    have hh:=congrArg (fun n:ℕ=>(n:ℝ)) (hEq p hp)
    push_cast at hh
    rw [←sum_filter]
    have hsum:(∑q∈S.filter (fun q=>p<q),(v p (G q (e q+1)):ℝ)*Real.log (p:ℝ))=
      (∑q∈S.filter (fun q=>p<q),(v p (G q (e q+1)):ℝ))*Real.log (p:ℝ):=by rw [sum_mul]
    rw [hsum]
    rw [hh]
    ring
  have hOut:∀q∈S,(∑p∈S,if p<q then c q p else 0)≤A q:=by
    intro q hq
    rw [←sum_filter]
    unfold c A
    calc
      _ ≤ Real.log (G q (e q+1):ℝ):=valuation_log_bound (fun p hp=>hS p (mem_filter.mp hp).1) (Gpos _ _ (by omega))
      _ ≤ Real.log ((q:ℝ)^(e q+1)):=by
        apply Real.log_le_log
        · exact_mod_cast Gpos q (e q+1) (by omega)
        · rw [←Nat.cast_pow]
          exact_mod_cast (geom_lt (hS q hq).one_lt (e q+1)).le
      _ = _ :=by rw [Real.log_pow];push_cast;ring
  exact DescendingMass.weighted_conservation S A I c hI hC hE hOut

#print axioms log_powprod
#print axioms valuation_log_bound
#print axioms row_budget
end DescendingLogBudget
