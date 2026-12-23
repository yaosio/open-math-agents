import FinitePoweredBudget
namespace FinitePoweredPath
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid FinitePoweredBudget
set_option maxHeartbeats 10000000

def base (k:ℕ):ℕ := 2*k+3

def abund (k e:ℕ):ℚ := (G (base k) (e+1):ℚ)/(base k:ℚ)^e

theorem abund_bounds (k e:ℕ): 0≤abund k e∧abund k e≤(2*(k:ℚ)+3)/(2*(k:ℚ)+2) := by
  have hp : 0<(base k:ℚ) := by unfold base; positivity
  have hp1 : 0<(base k:ℚ)-1 := by
    unfold base
    push_cast
    have hk : (0:ℚ)≤k := by positivity
    linarith
  have hGeo:=geom_sum_mul (base k:ℚ) (e+1)
  have heq : (G (base k) (e+1):ℚ)*((base k:ℚ)-1)=(base k:ℚ)^(e+1)-1 := by
    simpa [G] using hGeo
  have hBound : abund k e≤(base k:ℚ)/((base k:ℚ)-1) := by
    unfold abund
    apply (div_le_div_iff₀ (pow_pos hp _) hp1).2
    rw [heq,pow_succ]
    linarith
  refine ⟨by unfold abund; positivity,?_⟩
  convert hBound using 1
  unfold base
  push_cast
  ring_nf

theorem geom_strict (k e:ℕ) (he:0<e): (base k)^e<G (base k) (e+1) := by
  have h:=Gpos (base k) e he
  simp [G,sum_range_succ] at h ⊢
  omega

/-- A residual stock path using each odd prime-power base at most once.
We deliberately allow composite odd bases in this abstract bound; applying
it to actual primes gives the desired funding-search bound. -/
inductive Path (F:ℕ):Finset ℕ→ℕ→ℕ→Prop
  | start : Path F ∅ F 0
  | extend {S:Finset ℕ} {Z N k e Z':ℕ} (hP:Path F S Z N) (hk:k∉S)
      (he:0<e) (hPay:(base k)^e∣Z)
      (hNext:Z'*(base k)^e=Z*G (base k) (e+1)) : Path F (insert k S) Z' (N+1)

theorem invariants {F S Z N} (hF:0<F) (hP:Path F S Z N):
    0<Z∧F+N≤Z∧(∀ k∈S,base k≤Z)∧
      ∃ w:ℕ→ℚ,(∀ k∈S,0≤w k∧w k≤(2*(k:ℚ)+3)/(2*(k:ℚ)+2))∧
      (Z:ℚ)=F*∏ k∈S,w k := by
  induction hP with
  | start => exact ⟨hF,by omega,by simp,fun _=>1,by simp,by simp⟩
  | @extend S Z N k e Z' hP hk he hPay hNext ih =>
    obtain ⟨hZ,hFN,hBases,w,hW,hLedger⟩:=ih
    have hp:0<base k:=by unfold base;omega
    have hpow:0<(base k)^e:=pow_pos hp _
    have hstrict:Z<Z' := by
      by_contra! h
      have hh:=Nat.mul_le_mul_right ((base k)^e) h
      have hs:=Nat.mul_lt_mul_of_pos_left (geom_strict k e he) hZ
      rw [hNext] at hh
      omega
    have hkZ:base k≤Z := (Nat.le_self_pow (by omega : e≠0) (base k)).trans (Nat.le_of_dvd hZ hPay)
    refine ⟨by omega,by omega,?_,Function.update w k (abund k e),?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hm
      · omega
      · exact (hBases j hm).trans hstrict.le
    · intro j hj
      rcases mem_insert.mp hj with rfl|hm
      · simpa using abund_bounds _ e
      · have hne:j≠k:=fun h=>hk (h▸hm)
        simpa [Function.update_of_ne hne] using hW j hm
    · have hProd : (∏ j∈S,Function.update w k (abund k e) j)=∏ j∈S,w j := by
        apply prod_congr rfl
        intro j hj
        apply Function.update_of_ne
        exact fun h=>hk (h▸hj)
      rw [prod_insert hk,hProd,Function.update_self,←mul_assoc,mul_comm (F:ℚ),mul_assoc,←hLedger]
      have hNextQ : (Z':ℚ)*(base k:ℚ)^e=(Z:ℚ)*(G (base k) (e+1):ℚ) := by exact_mod_cast hNext
      unfold abund
      rw [mul_comm, ←mul_div_assoc]
      exact (eq_div_iff (by positivity : (base k:ℚ)^e≠0)).2 hNextQ

/-- Absolute bound for every finite paid odd-prime-power path, and for
its number of steps. There is no arbitrarily high cutoff to guess. -/
theorem finite {F S Z N} (hF:0<F) (hP:Path F S Z N): Z≤F^2∧N≤F^2-F := by
  obtain ⟨hZ,hFN,hBases,w,hW,hLedger⟩:=invariants hF hP
  let M:ℕ:=(Z-1)/2
  have hM:2*M+1≤Z:=by dsimp [M];omega
  have hS:S⊆range M:=by
    intro k hk
    have hb:=hBases k hk
    unfold base at hb
    simp only [mem_range]
    dsimp [M]
    omega
  have hB:=residual_bound hZ hS hM w hW hLedger
  exact ⟨hB,by omega⟩

/-- Every proposed next prime power of a funded path divides a residual
which is at most F², so its size is absolutely bounded. -/
theorem next_power_bound {F S Z N k e} (hF:0<F) (hP:Path F S Z N) (hPay:(base k)^e∣Z): (base k)^e≤F^2 :=
  (Nat.le_of_dvd (invariants hF hP).1 hPay).trans (finite hF hP).1

#print axioms finite
#print axioms next_power_bound
end FinitePoweredPath
