import ThreeRowApprox
namespace ThreeRowReveal
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open CyclicBlockWalk RankTwoSaturation RankTwoPrimeBound
set_option maxHeartbeats 1000000
/-- A one-sided product difference bound; the sign of an individual
difference is harmless since the other two factors are nonnegative. -/
theorem product_le_error {a b c u v w δ:ℚ}
    (_ha:1≤a∧a≤2) (hb:1≤b∧b≤2) (hc:1≤c∧c≤2)
    (hu:1≤u∧u≤2) (hv:1≤v∧v≤2) (_hw:1≤w∧w≤2)
    (hδ:0≤δ) (h1:a-u≤δ) (h2:b-v≤δ) (h3:c-w≤δ):
    a*b*c-u*v*w≤12*δ:=by
  have hb0:0≤b:=zero_le_one.trans hb.1
  have hc0:0≤c:=zero_le_one.trans hc.1
  have hu0:0≤u:=zero_le_one.trans hu.1
  have hv0:0≤v:=zero_le_one.trans hv.1
  have hA:(a-u)*b*c≤4*δ:=by
    calc
      _≤δ*b*c:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hb0) hc0
      _≤δ*2*c:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.2 hδ) hc0
      _≤δ*2*2:=mul_le_mul_of_nonneg_left hc.2 (mul_nonneg hδ (by norm_num))
      _=_:=by ring
  have hB:u*(b-v)*c≤4*δ:=by
    calc
      _≤u*δ*c:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hu0) hc0
      _≤2*δ*c:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hδ) hc0
      _≤2*δ*2:=mul_le_mul_of_nonneg_left hc.2 (mul_nonneg (by norm_num) hδ)
      _=_:=by ring
  have hC:u*v*(c-w)≤4*δ:=by
    calc
      _≤u*v*δ:=mul_le_mul_of_nonneg_left h3 (mul_nonneg hu0 hv0)
      _≤2*2*δ:=mul_le_mul_of_nonneg_right (mul_le_mul hu.2 hv.2 hv0 (by norm_num)) hδ
      _=_:=by ring
  rw [show a*b*c-u*v*w=(a-u)*b*c+u*(b-v)*c+u*v*(c-w) by ring]
  calc
    _≤4*δ+4*δ+4*δ:=add_le_add (add_le_add hA hB) hC
    _=_:=by ring

theorem product_error {a b c u v w δ:ℚ}
    (ha:1≤a∧a≤2) (hb:1≤b∧b≤2) (hc:1≤c∧c≤2)
    (hu:1≤u∧u≤2) (hv:1≤v∧v≤2) (hw:1≤w∧w≤2)
    (hδ:0≤δ) (h1:|a-u|≤δ) (h2:|b-v|≤δ) (h3:|c-w|≤δ):
    |a*b*c-u*v*w|≤12*δ:=by
  have hUp:=product_le_error ha hb hc hu hv hw hδ (abs_le.mp h1).2 (abs_le.mp h2).2 (abs_le.mp h3).2
  have h1':u-a≤δ:=by linarith only [(abs_le.mp h1).1]
  have h2':v-b≤δ:=by linarith only [(abs_le.mp h2).1]
  have h3':w-c≤δ:=by linarith only [(abs_le.mp h3).1]
  have hDn:=product_le_error hu hv hw ha hb hc hδ h1' h2' h3'
  exact abs_le.mpr ⟨by linarith only [hDn],hUp⟩

def next (F C:ℕ):ℕ:=24*F*C^3+1
def iter (F:ℕ):ℕ→ℕ
  | 0=>2
  | i+1=>next F (iter F i)

theorem next_mono {F C:ℕ} (hF:0<F) (_hC:0<C):C≤next F C:=by
  unfold next
  have hPow:C≤C^3:=Nat.le_self_pow (by decide) _
  have hh:C^3≤24*F*C^3:=Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hF)
  omega

/-- If an exact paid three-row ratio differs from its rational
approximation, at least one base or full power is newly revealed. -/
theorem strict_reveal {F Z p r s a b c C:ℕ}
    (hF:0<F) (_hZ:0<Z) (hC:0<C)
    (hp:2≤p) (hr:2≤r) (hs:2≤s) (ha:0<a) (hb:0<b) (hc:0<c)
    (hEq:(Z:ℚ)/F=row p a*row r b*row s c)
    (hNe:(Z:ℚ)/F≠ap p a C*ap r b C*ap s c C):
    tag p a C+tag r b C+tag s c C <
      tag p a (next F C)+tag r b (next F C)+tag s c (next F C):=by
  let D:=next F C
  have hD:0<D:=by unfold D next;omega
  have hCD:C≤D:=next_mono hF hC
  have hm1:=tag_mono (p:=p) (e:=a) hCD
  have hm2:=tag_mono (p:=r) (e:=b) hCD
  have hm3:=tag_mono (p:=s) (e:=c) hCD
  by_contra! hNot
  change tag p a D+tag r b D+tag s c D≤tag p a C+tag r b C+tag s c C at hNot
  have he1:tag p a C=tag p a D:=by omega
  have he2:tag r b C=tag r b D:=by omega
  have he3:tag s c C=tag s c D:=by omega
  have hErr:=product_error
    ⟨(row_gt_one hp ha).le,(row_lt_sat hp).le.trans (sat_bounds hp).2⟩
    ⟨(row_gt_one hr hb).le,(row_lt_sat hr).le.trans (sat_bounds hr).2⟩
    ⟨(row_gt_one hs hc).le,(row_lt_sat hs).le.trans (sat_bounds hs).2⟩
    (ap_bounds hp ha) (ap_bounds hr hb) (ap_bounds hs hc) (by positivity)
    (error_same hp ha hD he1) (error_same hr hb hD he2) (error_same hs hc hD he3)
  have hError:|(Z:ℚ)/F-ap p a C*ap r b C*ap s c C|≤24/(D:ℚ):=by
    rw [hEq];convert hErr using 1; ring
  let N:=apNum p a C*apNum r b C*apNum s c C
  let V:=apDen p a C*apDen r b C*apDen s c C
  have hAp:ap p a C*ap r b C*ap s c C=(N:ℚ)/V:=by
    unfold ap N V
    push_cast
    ring
  have hVp:0<V:=Nat.mul_pos (Nat.mul_pos (den_pos_le (e:=a) hp hC).1 (den_pos_le (e:=b) hr hC).1) (den_pos_le (e:=c) hs hC).1
  have hVcap:V≤C^3:=by
    have hh:=Nat.mul_le_mul (Nat.mul_le_mul (den_pos_le (e:=a) hp hC).2 (den_pos_le (e:=b) hr hC).2) (den_pos_le (e:=c) hs hC).2
    simpa [V,pow_succ] using hh
  rw [hAp] at hError hNe
  have hGap:1/((F:ℚ)*V)≤|(Z:ℚ)/F-(N:ℚ)/V|:=by
    rcases lt_or_gt_of_ne hNe with h|h
    · rw [abs_of_neg (sub_neg.mpr h),neg_sub]
      exact RankTwoSaturation.gap hF hVp h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
      simpa [mul_comm] using RankTwoSaturation.gap hVp hF h
  have hOne:1/((F:ℚ)*C^3)≤1/((F:ℚ)*V):=by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hVcap) (by positivity)
  have hStrict:24/(D:ℚ)<1/((F:ℚ)*C^3):=by
    have hFQ:0<(F:ℚ):=by exact_mod_cast hF
    have hCQ:0<(C:ℚ):=by exact_mod_cast hC
    unfold D next
    push_cast
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  exact (not_le_of_gt hStrict) (hOne.trans (hGap.trans hError))

/-- At most six refinement steps either give a precise saturation
equality or bound every prime power. The sequence is explicit. -/
theorem bound_or_saturation {F Z p r s a b c:ℕ}
    (hF:0<F) (hZ:0<Z) (hp:2≤p) (hr:2≤r) (hs:2≤s)
    (ha:0<a) (hb:0<b) (hc:0<c)
    (hEq:(Z:ℚ)/F=row p a*row r b*row s c):
    (p^(a+1)≤ iter F 6 ∧ r^(b+1)≤ iter F 6 ∧ s^(c+1)≤ iter F 6) ∨
    ∃i<6, (Z:ℚ)/F=ap p a (iter F i)*ap r b (iter F i)*ap s c (iter F i):=by
  by_cases h:∃i<6, (Z:ℚ)/F=ap p a (iter F i)*ap r b (iter F i)*ap s c (iter F i)
  · exact Or.inr h
  left
  have hPos:∀i,0< iter F i:=by intro i;cases i <;> simp [iter,next]
  have hScore:∀i≤6,i≤tag p a (iter F i)+tag r b (iter F i)+tag s c (iter F i):=by
    intro i
    induction i with
    | zero=>intro _;omega
    | succ i ih=>
      intro hi
      have hIH:=ih (by omega)
      have hNe:(Z:ℚ)/F≠ap p a (iter F i)*ap r b (iter F i)*ap s c (iter F i):=fun he=>h ⟨i,by omega,he⟩
      have hh:=strict_reveal hF hZ (hPos i) hp hr hs ha hb hc hEq hNe
      change _<tag p a (iter F (i+1))+tag r b (iter F (i+1))+tag s c (iter F (i+1)) at hh
      omega
  have hh:=hScore 6 (by decide)
  have h1:=tag_le p a (iter F 6)
  have h2:=tag_le r b (iter F 6)
  have h3:=tag_le s c (iter F 6)
  exact ⟨tag_full (by omega),tag_full (by omega),tag_full (by omega)⟩

#print axioms bound_or_saturation
end ThreeRowReveal
