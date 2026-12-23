import ResidualWalk
namespace FinitePoweredBudget
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 8000000

def rat (k : ℕ) : ℚ := (2*(k:ℚ)+3)/(2*(k:ℚ)+1)

theorem rat_one (k : ℕ) : 1 ≤ rat k := by
  unfold rat
  apply (le_div_iff₀ (by positivity)).2
  linarith

theorem telescope (N : ℕ) : ∏ k ∈ range N, rat k = 2*(N:ℚ)+1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, ih, rat, Nat.cast_succ]
    have h : (2*(N:ℚ)+1) ≠ 0 := by positivity
    field_simp
    ring

theorem ratio_bound (k : ℕ) : ((2*(k:ℚ)+3)/(2*(k:ℚ)+2))^2 ≤ rat k := by
  unfold rat
  have h1 : 0 < 2*(k:ℚ)+1 := by positivity
  have h2 : 0 < 2*(k:ℚ)+2 := by positivity
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) h1).2
  nlinarith [show 0 ≤ (k:ℚ) by positivity]

/-- A finite product of abundancy factors at distinct odd bases at most
Z is at most sqrt(Z), by telescoping across all intervening odd integers. -/
theorem product_square_bound {S : Finset ℕ} {N : ℕ} (hS:S⊆range N)
    (w:ℕ→ℚ) (hW:∀ k∈S, 0≤w k ∧ w k≤(2*(k:ℚ)+3)/(2*(k:ℚ)+2)) :
    (∏ k∈S,w k)^2≤2*(N:ℚ)+1 := by
  rw [← prod_pow]
  calc
    _ ≤ ∏ k∈S,rat k := prod_le_prod (fun k _=>sq_nonneg _) (fun k hk=>
      (pow_le_pow_left₀ (hW k hk).1 (hW k hk).2 2).trans (ratio_bound k))
    _ ≤ ∏ k∈range N,rat k := prod_le_prod_of_subset_of_one_le hS (fun k _=>le_trans zero_le_one (rat_one k)) (fun k _ _=>rat_one k)
    _ = _ := telescope N

/-- If the accumulated residual Z is at least every odd base used so far,
then its value is at most F^2, independent of all exponent choices. -/
theorem residual_bound {F Z N : ℕ} (hZ:0<Z) {S:Finset ℕ} (hS:S⊆range N)
    (hN:2*N+1≤Z) (w:ℕ→ℚ) (hW:∀ k∈S, 0≤w k∧w k≤(2*(k:ℚ)+3)/(2*(k:ℚ)+2))
    (hLedger:(Z:ℚ)=F*∏ k∈S,w k) : Z≤F^2 := by
  have hProd:=product_square_bound hS w hW
  have hNQ : 2*(N:ℚ)+1≤(Z:ℚ) := by exact_mod_cast hN
  have hSq : (Z:ℚ)^2≤(F:ℚ)^2*(Z:ℚ) := by
    calc
      (Z:ℚ)^2 = (F:ℚ)^2*(∏ k∈S,w k)^2 := by rw [hLedger,mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hProd.trans hNQ) (sq_nonneg (F:ℚ))
  have hZQ : 0<(Z:ℚ) := by exact_mod_cast hZ
  have hRes : (Z:ℚ)≤(F:ℚ)^2 := by nlinarith
  exact_mod_cast hRes

#print axioms product_square_bound
#print axioms residual_bound
end FinitePoweredBudget
