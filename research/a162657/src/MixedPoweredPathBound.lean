import FinitePoweredPath
namespace MixedPoweredPathBound
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid FinitePoweredBudget FinitePoweredPath
set_option maxHeartbeats 10000000

def cap (b:Bool):ℚ:=if b then 2 else 1

def row2 (e:ℕ):ℚ:=(G 2 (e+1):ℚ)/2^e

theorem two_bound (e:ℕ):0≤row2 e∧row2 e≤2 := by
  refine ⟨by unfold row2;positivity,?_⟩
  have hGeo:=geom_sum_mul (2:ℚ) (e+1)
  have heq:(G 2 (e+1):ℚ)=2^(e+1)-1:=by norm_num at hGeo;simpa [G] using hGeo
  unfold row2
  apply (div_le_iff₀ (by positivity)).2
  rw [heq,pow_succ]
  linarith

theorem step_strict {r e Z Z':ℕ} (_hr:0<r) (he:0<e) (hZ:0<Z)
    (hEq:Z'*r^e=Z*G r (e+1)):Z<Z' := by
  have hGeo:G r (e+1)>r^e:=by have hh:=Gpos r e he; simp [G,sum_range_succ] at hh ⊢;omega
  by_contra! h
  have hLe:=Nat.mul_le_mul_right (r^e) h
  rw [hEq] at hLe
  have hLt:=Nat.mul_lt_mul_of_pos_left hGeo hZ
  omega

theorem step_ratio {r e Z Z':ℕ} (hr:0<r) (hEq:Z'*r^e=Z*G r (e+1)):
    (Z':ℚ)=(Z:ℚ)*((G r (e+1):ℚ)/(r:ℚ)^e) := by
  rw [←mul_div_assoc]
  exact (eq_div_iff (by positivity : (r:ℚ)^e≠0)).2 (by exact_mod_cast hEq)

/-- A paid path allowing the prime 2 at most once, and every distinct odd
base at most once. All steps fully pay their own prime-power debt. -/
inductive MixedPath (F:ℕ):Finset ℕ→Bool→ℕ→ℕ→Prop
  | start : MixedPath F ∅ false F 0
  | odd {S:Finset ℕ} {B:Bool} {Z N k e Z':ℕ} (hP:MixedPath F S B Z N) (hk:k∉S)
      (he:0<e) (hPay:(base k)^e∣Z) (hNext:Z'*(base k)^e=Z*G (base k) (e+1)) :
      MixedPath F (insert k S) B Z' (N+1)
  | even {S:Finset ℕ} {Z N e Z':ℕ} (hP:MixedPath F S false Z N) (he:0<e)
      (hPay:2^e∣Z) (hNext:Z'*2^e=Z*G 2 (e+1)) : MixedPath F S true Z' (N+1)

theorem invariants {F S B Z N} (hF:0<F) (hP:MixedPath F S B Z N):
    0<Z∧F+N≤Z∧(∀k∈S,base k≤Z)∧
      ∃w:ℕ→ℚ,(∀k∈S,0≤w k∧w k≤(2*(k:ℚ)+3)/(2*(k:ℚ)+2))∧
      (Z:ℚ)≤F*cap B*∏ k∈S,w k := by
  induction hP with
  | start => exact ⟨hF,by omega,by simp,fun _=>1,by simp,by simp [cap]⟩
  | @odd S B Z N k e Z' hP hk he hPay hNext ih =>
    obtain ⟨hZ,hFN,hBases,w,hW,hLedger⟩:=ih
    have hp:0<base k:=by unfold base;omega
    have hStrict:=step_strict hp he hZ hNext
    have hkZ:base k≤Z:=(Nat.le_self_pow (by omega :e≠0) _).trans (Nat.le_of_dvd hZ hPay)
    refine ⟨by omega,by omega,?_,Function.update w k (abund k e),?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hm
      · omega
      · exact (hBases j hm).trans hStrict.le
    · intro j hj
      rcases mem_insert.mp hj with rfl|hm
      · simpa using abund_bounds _ e
      · have hne:j≠k:=fun h=>hk (h▸hm)
        simpa [Function.update_of_ne hne] using hW j hm
    · have hProd:(∏ j∈S,Function.update w k (abund k e) j)=∏ j∈S,w j:=by
        apply prod_congr rfl
        intro j hj
        apply Function.update_of_ne
        exact fun h=>hk (h▸hj)
      rw [prod_insert hk,hProd,Function.update_self]
      calc
        (Z':ℚ)=(Z:ℚ)*abund k e := step_ratio hp hNext
        _≤(F*cap B*∏ j∈S,w j)*abund k e := mul_le_mul_of_nonneg_right hLedger (abund_bounds _ _).1
        _=_ := by ring
  | @even S Z N e Z' hP he hPay hNext ih =>
    obtain ⟨hZ,hFN,hBases,w,hW,hLedger⟩:=ih
    have hStrict:=step_strict (by decide :0<2) he hZ hNext
    refine ⟨by omega,by omega,fun k hk=>(hBases k hk).trans hStrict.le,w,hW,?_⟩
    calc
      (Z':ℚ)=(Z:ℚ)*row2 e := step_ratio (by decide :0<2) hNext
      _≤(Z:ℚ)*2:=mul_le_mul_of_nonneg_left (two_bound e).2 (by positivity)
      _≤(F*cap false*∏ j∈S,w j)*2:=mul_le_mul_of_nonneg_right hLedger (by norm_num)
      _=_:=by simp [cap];ring

/-- Adding one binary row multiplies the absolute residual bound by at
most four; the bound does not depend on the number of powered helpers. -/
theorem finite {F S B Z N} (hF:0<F) (hP:MixedPath F S B Z N):Z≤4*F^2∧N≤4*F^2-F := by
  obtain ⟨hZ,hFN,hBases,w,hW,hLedger⟩:=invariants hF hP
  let M:ℕ:=(Z-1)/2
  have hM:2*M+1≤Z:=by dsimp [M];omega
  have hS:S⊆range M:=by
    intro k hk
    have hb:=hBases k hk
    unfold base at hb
    simp only [mem_range]
    dsimp [M];omega
  have hProd:=product_square_bound hS w hW
  have hMQ:2*(M:ℚ)+1≤(Z:ℚ):=by exact_mod_cast hM
  have hCap:0≤cap B∧cap B≤2:=by cases B <;> norm_num [cap]
  have hProd0:0≤∏ k∈S,w k:=prod_nonneg fun k hk=>(hW k hk).1
  have hLedger2:(Z:ℚ)≤(2*(F:ℚ))*(∏ k∈S,w k):=by
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCap.2 (by positivity :0≤(F:ℚ))) hProd0
    exact hLedger.trans (by simpa [mul_comm (F:ℚ) 2] using hh)
  have hSq:(Z:ℚ)^2≤(2*(F:ℚ))^2*(Z:ℚ):=by
    calc
      _≤((2*(F:ℚ))*(∏ k∈S,w k))^2:=pow_le_pow_left₀ (by positivity) hLedger2 _
      _=(2*(F:ℚ))^2*(∏ k∈S,w k)^2:=by rw [mul_pow]
      _≤_:=mul_le_mul_of_nonneg_left (hProd.trans hMQ) (sq_nonneg _)
  have hZQ:0<(Z:ℚ):=by exact_mod_cast hZ
  have hh:(Z:ℚ)≤4*(F:ℚ)^2:=by nlinarith
  have hhN:Z≤4*F^2:=by exact_mod_cast hh
  exact ⟨hhN,by omega⟩

#print axioms finite
end MixedPoweredPathBound
