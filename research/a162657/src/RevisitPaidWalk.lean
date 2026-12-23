import SmoothCouponLowerBound
namespace RevisitPaidWalk
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicBlockWalk FinitePoweredPath RankTwoSaturation
set_option maxHeartbeats 10000000

/-- A paid walk may revisit an already-used prime, increasing its
exponent. The exact residual ledger is checked after each change.
Unlike the distinct-prime walk, this permits genuine cycles. -/
inductive Walk (n:ℕ):ℕ→ℕ→ℕ→Prop
  | start:Walk n 1 n 0
  | step {m Z k r d W:ℕ} (h:Walk n m Z k) (hr:r.Prime) (hd:0<d)
      (hPay:r^d∣Z) (hGrow:Z<W) (hLedger:n*sig (m*r^d)=(m*r^d)*W):
      Walk n (m*r^d) W (k+1)

theorem invariants {n m Z k:ℕ} (hn:0<n) (h:Walk n m Z k):
    0<m∧0<Z∧n*sig m=m*Z∧n+k≤Z∧∀r∈m.primeFactors,r≤Z:=by
  induction h with
  | start => exact ⟨by decide,hn,by simp [sig],by omega,by simp⟩
  | @step m Z k r d W h hr hd hPay hGrow hLedger ih =>
    have hm:=ih.1
    have hZ:=ih.2.1
    have hM:0<m*r^d:=Nat.mul_pos hm (pow_pos hr.pos _)
    refine ⟨hM,by omega,hLedger,by have hh:=ih.2.2.2.1;omega,?_⟩
    intro s hs
    obtain ⟨hsP,hsD,_⟩:=Nat.mem_primeFactors.mp hs
    rcases hsP.dvd_mul.mp hsD with hOld|hNew
    · exact (ih.2.2.2.2 s (Nat.mem_primeFactors.mpr ⟨hsP,hOld,hm.ne'⟩)).trans hGrow.le
    · have hEq:s=r:=(Nat.prime_dvd_prime_iff_eq hsP hr).mp (hsP.dvd_of_dvd_pow hNew)
      subst s
      have hD:r∣Z:=(dvd_pow_self r hd.ne').trans hPay
      exact (Nat.le_of_dvd hZ hD).trans hGrow.le

/-- Independent of update history: if every prime of m is at most
the positive residual Z, squared abundance is at most 4Z. -/
theorem ratio_sq_stock {m Z:ℕ} (hm:0<m) (hZ:0<Z)
    (hS:∀r∈m.primeFactors,r≤Z):
    ((sig m:ℚ)/m)^2≤4*(Z:ℚ):=by
  classical
  let P:=m.primeFactors.erase 2
  let S:=P.image CyclicRankBound.idx
  let N:=(Z-1)/2
  have hBase (r:ℕ) (hr:r∈P):base (CyclicRankBound.idx r)=r:=
    CyclicRankBound.base_idx (Nat.mem_primeFactors.mp (mem_erase.mp hr).2).1 (mem_erase.mp hr).1
  have hInj:Set.InjOn CyclicRankBound.idx (↑P:Set ℕ):=by
    intro r hr s hs h
    have h1:=hBase r hr
    have h2:=hBase s hs
    rw [h] at h1
    exact h1.symm.trans h2
  let w (k:ℕ):ℚ:=row (base k) (m.factorization (base k))
  have hProd:(∏ k∈S,w k)=∏r∈P,row r (m.factorization r):=by
    unfold S
    rw [prod_image hInj]
    apply prod_congr rfl
    intro r hr
    simp only [w,hBase r hr]
  have hN:2*N+1≤Z:=by unfold N;omega
  have hSub:S⊆range N:=by
    intro k hk
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hk
    have hle:=hS r (mem_erase.mp hr).2
    have hb:=hBase r hr
    unfold base at hb
    exact mem_range.mpr (by unfold N;omega)
  have hW:∀k∈S,0≤w k∧w k≤(2*(k:ℚ)+3)/(2*(k:ℚ)+2):=by
    intro k _
    have hb:2≤base k:=by unfold base;omega
    have hh:=row_bounds (e:=m.factorization (base k)) hb
    unfold w
    refine ⟨hh.1,?_⟩
    convert hh.2 using 1
    simp [base,Nat.cast_add,Nat.cast_mul]
    congr 1
    ring
  have hSquare:=FinitePoweredBudget.product_square_bound hSub w hW
  have hNonneg:0≤∏ k∈S,w k:=prod_nonneg fun k hk=>(hW k hk).1
  have hR:((sig m:ℚ)/m)≤2*∏ k∈S,w k:=by
    rw [ratio_rows hm,hProd]
    rw [hProd] at hNonneg
    by_cases h2:2∈m.primeFactors
    · have hSet:insert 2 P=m.primeFactors:=insert_erase h2
      rw [←hSet,prod_insert (notMem_erase _ _)]
      have hb:row 2 (m.factorization 2)≤2:=by
        have hh:=(row_bounds (p:=2) (e:=m.factorization 2) (by decide)).2
        norm_num at hh;exact hh
      exact mul_le_mul_of_nonneg_right hb hNonneg
    · have hSet:P=m.primeFactors:=erase_eq_of_notMem h2
      rw [hSet] at hNonneg ⊢
      linarith
  have hNQ:2*(N:ℚ)+1≤Z:=by exact_mod_cast hN
  have hR0:0≤(sig m:ℚ)/m:=by positivity
  have hR2:=pow_le_pow_left₀ hR0 hR 2
  calc
    _≤(2*∏ k∈S,w k)^2:=hR2
    _=4*(∏ k∈S,w k)^2:=by ring
    _≤4*(2*(N:ℚ)+1):=mul_le_mul_of_nonneg_left hSquare (by norm_num)
    _≤_:=by linarith

/-- The old acyclic 4n² bound survives arbitrary revisits and
arbitrary exponent increases, provided the ledger remains paid. -/
theorem residual_bound {n m Z k:ℕ} (hn:0<n) (h:Walk n m Z k):Z≤4*n^2:=by
  obtain ⟨hm,hZ,hEq,hSteps,hS⟩:=invariants hn h
  have hB:=ratio_sq_stock hm hZ hS
  have hRatio:(sig m:ℚ)/m=(Z:ℚ)/n:=by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    exact_mod_cast (show sig m*n=Z*m by rw [mul_comm (sig m),hEq,mul_comm])
  rw [hRatio,div_pow] at hB
  have hN:0<(n:ℚ)^2:=by positivity
  have hh:= (div_le_iff₀ hN).mp hB
  have hzQ:0<(Z:ℚ):=by exact_mod_cast hZ
  have hFinal:(Z:ℚ)≤4*(n:ℚ)^2:=by
    apply (le_of_mul_le_mul_left ?_ hzQ)
    nlinarith
  exact_mod_cast hFinal

theorem bounds {n m Z k:ℕ} (hn:0<n) (h:Walk n m Z k):
    Z≤4*n^2∧k≤4*n^2-n∧m≤(4*n^2)^k:=by
  have hZ:=residual_bound hn h
  have hK: k≤4*n^2-n:=by have hh: n+k≤Z:=(invariants hn h).2.2.2.1;omega
  refine ⟨hZ,hK,?_⟩
  induction h with
  | start=>simp
  | @step m Z k r d W h hr hd hPay hGrow hLedger ih=>
    have hOld:=residual_bound hn h
    have hPos:0<Z:=(invariants hn h).2.1
    have hD:r^d≤4*n^2:=(Nat.le_of_dvd hPos hPay).trans hOld
    rw [pow_succ]
    exact Nat.mul_le_mul (ih hOld (by have hh: n+k≤Z:=(invariants hn h).2.2.2.1;omega)) hD

theorem sound {n m Z k:ℕ} (hn:0<n) (h:Walk n m Z k) (hAccept:n.Coprime Z):
    Den m=n:=by
  obtain ⟨hm,hZ,hEq,_,_⟩:=invariants hn h
  have hRatio:(sig m:ℚ)/m=(Z:ℚ)/n:=by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    exact_mod_cast (show sig m*n=Z*m by rw [mul_comm (sig m),hEq,mul_comm])
  unfold Den
  rw [hRatio,den_gcd hn,hAccept.gcd_eq_one,Nat.div_one]

#print axioms invariants
#print axioms residual_bound
#print axioms bounds
#print axioms sound
end RevisitPaidWalk
