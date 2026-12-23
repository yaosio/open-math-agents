import EvenPerfectTriple
namespace EvenThreeMultiperfect
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open CyclicBlockWalk RankTwoSaturation
set_option maxHeartbeats 5000000

theorem sat_antitone {p q:ℕ} (hp:2≤p) (h:p≤q):sat q≤sat p:=by
  have hpQ:(2:ℚ)≤p:=by exact_mod_cast hp
  have hpq:(p:ℚ)≤q:=by exact_mod_cast h
  unfold sat
  apply (div_le_div_iff₀ (by linarith :0<(q:ℚ)-1) (by linarith :0<(p:ℚ)-1)).mpr
  nlinarith

theorem triple_limit {p r s a b c:ℕ} (hp:2≤p) (hr:2≤r) (hs:2≤s)
    (ha:0<a) (hb:0<b) (hc:0<c):
    1<row p a*row r b*row s c∧row p a*row r b*row s c≤sat p*sat r*sat s:=by
  have h1:=row_gt_one hp ha
  have h2:=row_gt_one hr hb
  have h3:=row_gt_one hs hc
  have h12:1<row p a*row r b:=by
    have hh:=mul_lt_mul_of_pos_right h1 (by linarith :0<row r b)
    linarith
  have h123:1<row p a*row r b*row s c:=by
    have hh:=mul_lt_mul_of_pos_right h12 (by linarith :0<row s c)
    linarith
  have h12le:=mul_le_mul (row_lt_sat (a:=a) hp).le (row_lt_sat (a:=b) hr).le (by linarith :0≤row r b) (by have hh:=(sat_bounds hp).1;linarith :0≤sat p)
  have hSpos:0≤sat p*sat r:=mul_nonneg (by have hh:=(sat_bounds hp).1;linarith) (by have hh:=(sat_bounds hr).1;linarith)
  exact ⟨h123,mul_le_mul h12le (row_lt_sat (a:=c) hs).le (by linarith :0≤row s c) hSpos⟩

/-- Every even multiply-perfect number with exactly three distinct
prime factors has index 3 and is 120 or 672. In particular this
whole class supplies no new prime credit outside its own support. -/
theorem classify {r s a b c k:ℕ} (hr:r.Prime) (hs:s.Prime) (hr2:r≠2)
    (hrs:r<s) (ha:0<a) (hb:0<b) (hc:0<c)
    (h:row 2 a*row r b*row s c=(k:ℚ)):
    k=3∧(2^a*r^b*s^c=120∨2^a*r^b*s^c=672):=by
  have hr3:3≤r:=by have:=hr.two_le;omega
  have hs5:5≤s:=by have hh:=hs.eq_two_or_odd.resolve_left (by omega :s≠2);omega
  obtain ⟨hGt,hLt⟩:=triple_limit (by decide :2≤(2:ℕ)) hr.two_le hs.two_le ha hb hc
  rw [h] at hGt hLt
  have hLower:2≤k:=by exact_mod_cast hGt
  have hU:sat 2*sat r*sat s≤(15:ℚ)/4:=by
    have hrCap:=sat_antitone (p:=3) (by decide) hr3
    have hsCap:=sat_antitone (p:=5) (by decide) hs5
    have hR0:0≤sat r:=(zero_le_one.trans (sat_bounds hr.two_le).1)
    have hS0:0≤sat s:=(zero_le_one.trans (sat_bounds hs.two_le).1)
    have h2:0≤sat 2:=zero_le_one.trans (sat_bounds (by decide :2≤(2:ℕ))).1
    calc
      _≤sat 2*sat 3*sat 5:=mul_le_mul (mul_le_mul_of_nonneg_left hrCap h2) hsCap hS0 (mul_nonneg h2 (zero_le_one.trans (sat_bounds (by decide :2≤(3:ℕ))).1))
      _=_:=by norm_num [sat]
  have hk3:k≤3:=by
    have hh:(k:ℚ)<4:=lt_of_le_of_lt (hLt.trans hU) (by norm_num)
    have hhN:k<4:=by exact_mod_cast hh
    omega
  have hk:k=3:=by
    by_contra hNo
    have hK:k=2:=by omega
    rw [hK] at h
    exact EvenPerfectTriple.no_even_perfect_triple hr hs hr2 (by omega) hrs ha hb hc (h.trans (by norm_num [sat]))
  have hrEq:r=3:=by
    by_contra hNo
    have hr5:5≤r:=by have hh:=hr.eq_two_or_odd.resolve_left hr2;omega
    have hs7:7≤s:=by have hh:=hs.eq_two_or_odd.resolve_left (by omega :s≠2);omega
    have hrCap:=sat_antitone (p:=5) (by decide) hr5
    have hsCap:=sat_antitone (p:=7) (by decide) hs7
    have hS0:0≤sat s:=zero_le_one.trans (sat_bounds hs.two_le).1
    have h2:0≤sat 2:=zero_le_one.trans (sat_bounds (by decide :2≤(2:ℕ))).1
    have hCap:sat 2*sat r*sat s≤sat 2*sat 5*sat 7:=mul_le_mul (mul_le_mul_of_nonneg_left hrCap h2) hsCap hS0 (mul_nonneg h2 (zero_le_one.trans (sat_bounds (by decide :2≤(5:ℕ))).1))
    rw [hk] at hLt
    norm_num [sat] at hCap hLt
    have hh:=hLt.trans hCap
    norm_num at hh
  have hSat:(k:ℚ)=sat 2*sat r:=by rw [hk,hrEq];norm_num [sat]
  exact ⟨hk,RankThreeSaturationComplete.only_two_blocks hr hs hr2 hrs ha hb hc (h.trans hSat)⟩

#print axioms classify
end EvenThreeMultiperfect
