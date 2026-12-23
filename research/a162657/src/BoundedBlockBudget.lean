import PaidBlockAnchor
namespace BoundedBlockBudget
open Finset OddRankSquaredBound
set_option maxHeartbeats 9000000

/-- Aggregate bounded-rank cyclic-block estimate. If there are at most
K²(Z+1) distinct odd bases and the residual ledger includes at most one
binary factor, the absolute residual bound is quadratic in F.
The cardinal hypothesis follows from distinct small anchors in each
paid block, each block having at most K bases. -/
theorem final_bound {F Z K:ℕ} (hZ:0<Z) {S:Finset ℕ}
    (hCard:S.card≤K^2*(Z+1)) (w:ℕ→ℚ)
    (hW:∀ k∈S,0≤w k∧w k≤(2*(k:ℚ)+3)/(2*(k:ℚ)+2))
    (hLedger:(Z:ℚ)≤2*(F:ℚ)*∏ k∈S,w k):Z≤4*(4*K^2+1)*F^2 := by
  have hProd:=product_card_square S w hW
  have hCQ:(S.card:ℚ)≤(K:ℚ)^2*((Z:ℚ)+1):=by exact_mod_cast hCard
  have hZQ:0<(Z:ℚ):=by exact_mod_cast hZ
  have hZ1:(1:ℚ)≤Z:=by exact_mod_cast hZ
  have hC:2*(S.card:ℚ)+1≤(4*(K:ℚ)^2+1)*(Z:ℚ):=by
    have h1:=mul_le_mul_of_nonneg_left (show (Z:ℚ)+1≤2*(Z:ℚ) by linarith) (sq_nonneg (K:ℚ))
    nlinarith
  have hSq:(Z:ℚ)^2≤(2*(F:ℚ))^2*((4*(K:ℚ)^2+1)*(Z:ℚ)):=by
    calc
      _≤(2*(F:ℚ)*∏ k∈S,w k)^2:=pow_le_pow_left₀ hZQ.le hLedger _
      _=(2*(F:ℚ))^2*(∏ k∈S,w k)^2:=by rw [mul_pow]
      _≤_:=mul_le_mul_of_nonneg_left (hProd.trans hC) (sq_nonneg _)
  have hRes:(Z:ℚ)≤4*(4*(K:ℚ)^2+1)*(F:ℚ)^2:=by
    have hMul:(Z:ℚ)^2≤(4*(4*(K:ℚ)^2+1)*(F:ℚ)^2)*(Z:ℚ):=by convert hSq using 1; ring
    exact le_of_mul_le_mul_right (by simpa [pow_two] using hMul) hZQ
  exact_mod_cast hRes

#print axioms final_bound
end BoundedBlockBudget
