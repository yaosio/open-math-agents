import SeventeenSixRankThree
namespace FiniteSupportRowSearch
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicBlockWalk RankTwoSaturation
set_option maxHeartbeats 9000000

/-- Uniform product approximation with no rank restriction. Each
factor is in [0,2] and its error is at most δ. -/
theorem product_error {S:Finset ℕ} {f g:ℕ→ℚ} {δ:ℚ} (hδ:0≤δ)
    (hf:∀r∈S,0≤f r∧f r≤g r)
    (hg:∀r∈S,g r≤2)
    (he:∀r∈S,g r-f r≤δ):
    (∏r∈S,g r)-(∏r∈S,f r)≤(S.card:ℚ)*δ*2^S.card:=by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hn ih =>
    have hs:∀x∈S,0≤f x∧f x≤g x:=fun x hx=>hf x (mem_insert_of_mem hx)
    have hgS:∀x∈S,g x≤2:=fun x hx=>hg x (mem_insert_of_mem hx)
    have heS:∀x∈S,g x-f x≤δ:=fun x hx=>he x (mem_insert_of_mem hx)
    have hF:=hf r (mem_insert_self _ _)
    have hG:=hg r (mem_insert_self _ _)
    have hE:=he r (mem_insert_self _ _)
    have hG0:0≤g r:=hF.1.trans hF.2
    have hProd0:0≤∏x∈S,f x:=prod_nonneg fun x hx=>(hs x hx).1
    have hP:∏x∈S,f x≤∏x∈S,g x:=prod_le_prod (fun x hx=>(hs x hx).1) (fun x hx=>(hs x hx).2)
    have hCap:∏x∈S,f x≤2^S.card:=by
      simpa using (prod_le_prod (g:=fun _=> (2:ℚ)) (fun x hx=>(hs x hx).1) (fun x hx=>(hs x hx).2.trans (hgS x hx)))
    have hIH:=ih hs hgS heS
    have hDiff:0≤(∏x∈S,g x)-(∏x∈S,f x):=sub_nonneg.mpr hP
    rw [prod_insert hn,prod_insert hn,card_insert_of_notMem hn,Nat.cast_succ,pow_succ]
    calc
      _=g r*((∏x∈S,g x)-(∏x∈S,f x))+(g r-f r)*(∏x∈S,f x):=by ring
      _≤2*((S.card:ℚ)*δ*2^S.card)+δ*2^S.card:=add_le_add
        (mul_le_mul hG hIH hDiff (by norm_num))
        (mul_le_mul hE hCap hProd0 hδ)
      _≤_:=by
        have hh:0≤δ*(2:ℚ)^S.card:=mul_nonneg hδ (by positivity)
        nlinarith

theorem error_bound (S:Finset ℕ) (hS:∀r∈S,2≤r) (B:ℕ):
    (∏r∈S,sat r)-(∏r∈S,row r B)≤(S.card:ℚ)*(1/(2:ℚ)^B)*2^S.card:=by
  apply product_error (by positivity :0≤1/(2:ℚ)^B)
  · intro r hr
    exact ⟨(row_bounds (hS r hr)).1,(row_lt_sat (hS r hr)).le⟩
  · intro r hr
    exact (sat_bounds (hS r hr)).2
  · intro r hr
    have hh:=RankTwoPrimeBound.row_error_le (a:=B) (hS r hr)
    have hP:(2:ℚ)^B≤(r:ℚ)^B:=pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hS r hr) _
    exact hh.trans (one_div_le_one_div_of_le (by positivity) hP)

/-- The exact monotone-row search always finds a finite branching
threshold for any rational target strictly below saturation. -/
theorem exists_cutoff (S:Finset ℕ) (hS:∀r∈S,2≤r) {t:ℚ}
    (ht:t<∏r∈S,sat r):
    ∃B:ℕ,t<∏r∈S,row r B:=by
  let L:ℚ:=∏r∈S,sat r
  let C:ℚ:=(S.card:ℚ)*2^S.card
  have hGap:0<L-t:=sub_pos.mpr ht
  obtain ⟨B,hB⟩:=exists_nat_gt (C/(L-t))
  have h2B:B≤2^B:=(Nat.lt_two_pow_self).le
  have hPow:(B:ℚ)≤(2:ℚ)^B:=by exact_mod_cast h2B
  have hBig:C/(L-t)<(2:ℚ)^B:=hB.trans_le hPow
  have hSmall:C/(2:ℚ)^B<L-t:=by
    apply (div_lt_iff₀ (by positivity)).2
    have hh: C<(2:ℚ)^B*(L-t):=(div_lt_iff₀ hGap).mp hBig
    simpa [mul_comm] using hh
  have hE:=error_bound S hS B
  have hEq:(S.card:ℚ)*(1/(2:ℚ)^B)*2^S.card=C/(2:ℚ)^B:=by unfold C;ring
  rw [hEq] at hE
  refine ⟨B,?_⟩
  change L-∏r∈S,row r B≤C/(2:ℚ)^B at hE
  linarith

/-- A solution must reveal at least one exponent strictly below any
threshold whose uniform row product exceeds the target. Induction
on support size is therefore a terminating exact rational search. -/
theorem reveal {S:Finset ℕ} (hS:∀r∈S,2≤r) {t:ℚ} {B:ℕ} {e:ℕ→ℕ}
    (hcut:t<∏r∈S,row r B) (hEq:∏r∈S,row r (e r)=t):
    ∃r∈S,e r<B:=by
  by_contra! h
  have hle:∏r∈S,row r B≤∏r∈S,row r (e r):=
    prod_le_prod (fun r hr=>(row_bounds (hS r hr)).1)
      (fun r hr=>SeventeenSixRankThree.row_mono (hS r hr) (h r hr))
  rw [hEq] at hle
  exact (not_le_of_gt hcut) hle

/-- Saturation itself cannot occur for a nonempty finite support. -/
theorem strict_saturation {S:Finset ℕ} (hS:∀r∈S,2≤r) (hN:S.Nonempty) (e:ℕ→ℕ):
    (∏r∈S,row r (e r))<∏r∈S,sat r:=by
  classical
  obtain ⟨r,hr⟩:=hN
  let T:=S.erase r
  have hSet:insert r T=S:=insert_erase hr
  have hT:r∉T:=notMem_erase _ _
  have hPos:0<∏x∈T,sat x:=prod_pos fun x hx=>
    zero_lt_one.trans_le (sat_bounds (hS x (mem_erase.mp hx).2)).1
  have hRest:∏x∈T,row x (e x)≤∏x∈T,sat x:=prod_le_prod
    (fun x hx=>(row_bounds (hS x (mem_erase.mp hx).2)).1)
    (fun x hx=>(row_lt_sat (hS x (mem_erase.mp hx).2)).le)
  rw [←hSet,prod_insert hT,prod_insert hT]
  calc
    _≤row r (e r)*(∏x∈T,sat x):=mul_le_mul_of_nonneg_left hRest (row_bounds (hS r hr)).1
    _<sat r*(∏x∈T,sat x):=mul_lt_mul_of_pos_right (row_lt_sat (hS r hr)) hPos

/-- Exact recursion step behind the finite-support solver. For
a computed threshold B, branch over one row below B and solve
the reduced target on one fewer prime. -/
theorem branch_iff {S:Finset ℕ} (hS:∀r∈S,2≤r) {t:ℚ} {B:ℕ}
    (hcut:t<∏r∈S,row r B):
    (∃e:ℕ→ℕ,(∀r∈S,0<e r)∧∏r∈S,row r (e r)=t) ↔
    ∃r∈S,∃a:ℕ,0<a∧a<B∧∃e:ℕ→ℕ,
      (∀s∈S.erase r,0<e s)∧∏s∈S.erase r,row s (e s)=t/row r a:=by
  classical
  constructor
  · rintro ⟨e,he,hEq⟩
    obtain ⟨r,hr,hB⟩:=reveal hS hcut hEq
    refine ⟨r,hr,e r,he r hr,hB,e,fun s hs=>he s (mem_erase.mp hs).2,?_⟩
    have hPos:0<row r (e r):=zero_lt_one.trans (row_gt_one (hS r hr) (he r hr))
    apply (eq_div_iff hPos.ne').2
    rw [←hEq]
    conv_rhs => rw [←insert_erase hr,prod_insert (notMem_erase _ _)]
    ring
  · rintro ⟨r,hr,a,ha,hB,e,he,hEq⟩
    let E:ℕ→ℕ:=fun s=>if s=r then a else e s
    refine ⟨E,?_,?_⟩
    · intro s hs
      by_cases h:s=r
      · simp [E,h,ha]
      · simp [E,h,he s (mem_erase.mpr ⟨h,hs⟩)]
    · have hProd:∏s∈S.erase r,row s (E s)=∏s∈S.erase r,row s (e s):=by
        apply prod_congr rfl
        intro s hs
        simp [E,(mem_erase.mp hs).1]
      rw [←insert_erase hr,prod_insert (notMem_erase _ _),hProd,hEq]
      simp only [E,if_pos rfl]
      have hp:0<row r a:=zero_lt_one.trans (row_gt_one (hS r hr) ha)
      field_simp

#print axioms product_error
#print axioms exists_cutoff
#print axioms reveal
#print axioms strict_saturation
#print axioms branch_iff
end FiniteSupportRowSearch
