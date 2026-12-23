import OddRankSquaredBound
namespace PaidBlockAnchor
open Finset
set_option maxHeartbeats 10000000

theorem power_bound (M k:ℕ) (hM:2≤M) (hk:k<M):((M:ℚ)/((M:ℚ)-1))^k≤(M:ℚ)/((M:ℚ)-(k:ℚ)):=by
  induction k with
  | zero => simp [show (M:ℚ)≠0 by positivity]
  | succ k ih =>
    have hK:k<M:=by omega
    have hMQ:0<(M:ℚ):=by positivity
    have hMQ2:(2:ℚ)≤M:=by exact_mod_cast hM
    have hM1:0<(M:ℚ)-1:=by linarith
    have hKQ:(k:ℚ)+1<(M:ℚ):=by exact_mod_cast hk
    have hD:0<(M:ℚ)-(k:ℚ):=by linarith
    have hD':0<(M:ℚ)-(k:ℚ)-1:=by linarith
    rw [pow_succ,Nat.cast_succ]
    calc
      _≤((M:ℚ)/((M:ℚ)-(k:ℚ)))*((M:ℚ)/((M:ℚ)-1)):=mul_le_mul_of_nonneg_right (ih hK) (by positivity)
      _≤_:=by
        rw [div_mul_div_comm]
        apply (div_le_div_iff₀ (mul_pos hD hM1) (by linarith :0<(M:ℚ)-((k:ℚ)+1))).2
        ring_nf
        nlinarith [mul_nonneg (show (0:ℚ)≤M by positivity) (show (0:ℚ)≤k by positivity)]

/-- Any disjoint paid nontrivial block of rank at most K has at least one
prime at most K(Z+1), purely because an integral residual must increase
by at least one. No bound on the block's other primes or powers needed. -/
theorem small_anchor {Z Z' K:ℕ} (hZ:0<Z) (hK:0<K) (hInc:Z<Z') (S:Finset ℕ)
    (hCard:S.card≤K) (_hBase:∀r∈S,2≤r) (w:ℕ→ℚ)
    (hW:∀r∈S,0≤w r∧w r≤(r:ℚ)/((r:ℚ)-1))
    (hLedger:(Z':ℚ)=Z*∏r∈S,w r):∃r∈S,r≤K*(Z+1):=by
  by_contra! hNo
  let M:=K*(Z+1)+1
  have hM:2≤M:=by dsimp [M];nlinarith
  have hKM:K<M:=by dsimp [M];nlinarith
  have hMQ:(2:ℚ)≤M:=by exact_mod_cast hM
  have hM1:0<(M:ℚ)-1:=by linarith
  have hR (r:ℕ) (hr:r∈S):(r:ℚ)/((r:ℚ)-1)≤(M:ℚ)/((M:ℚ)-1):=by
    have hh:M≤r:=by dsimp [M];have h:=hNo r hr;omega
    have hhq:(M:ℚ)≤r:=by exact_mod_cast hh
    have hR:0<(r:ℚ)-1:=by linarith
    apply (div_le_div_iff₀ hR hM1).2
    nlinarith
  have hProd:∏ r∈S,w r≤(M:ℚ)/((M:ℚ)-(K:ℚ)):=by
    calc
      _≤∏ r∈S,(M:ℚ)/((M:ℚ)-1):=prod_le_prod (fun r hr=>(hW r hr).1) (fun r hr=>(hW r hr).2.trans (hR r hr))
      _=((M:ℚ)/((M:ℚ)-1))^S.card:=by rw [prod_const]
      _≤((M:ℚ)/((M:ℚ)-1))^K:=pow_le_pow_right₀ ((le_div_iff₀ hM1).2 (by linarith)) hCard
      _≤_:=power_bound M K hM hKM
  have hZQ:0<(Z:ℚ):=by exact_mod_cast hZ
  have hKQ:(K:ℚ)<M:=by exact_mod_cast hKM
  have hBound:(Z':ℚ)≤(Z:ℚ)*(M:ℚ)/((M:ℚ)-(K:ℚ)):=by
    rw [hLedger,mul_div_assoc];exact mul_le_mul_of_nonneg_left hProd hZQ.le
  have hStrict:(Z:ℚ)*(M:ℚ)/((M:ℚ)-(K:ℚ)) < (Z:ℚ)+1:=by
    apply (div_lt_iff₀ (by linarith :0<(M:ℚ)-(K:ℚ))).2
    have hEq:(M:ℚ)=(K:ℚ)*((Z:ℚ)+1)+1:=by exact_mod_cast (show M=K*(Z+1)+1 by rfl)
    rw [hEq];ring_nf;linarith
  have hIncQ:(Z:ℚ)+1≤Z':=by exact_mod_cast hInc
  linarith

#print axioms power_bound
#print axioms small_anchor
end PaidBlockAnchor
