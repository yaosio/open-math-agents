import RankTwoBinaryTrim
namespace RankTwoSaturation
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicBlockWalk
set_option maxHeartbeats 10000000

def sat (p:ℕ):ℚ:=(p:ℚ)/((p:ℚ)-1)

theorem sat_bounds {p:ℕ} (hp:2≤p):1≤sat p∧sat p≤2 := by
  have hP:(2:ℚ)≤p:=by exact_mod_cast hp
  have hp1:0<(p:ℚ)-1:=by linarith
  unfold sat
  exact ⟨(le_div_iff₀ hp1).2 (by linarith),(div_le_iff₀ hp1).2 (by linarith)⟩

theorem row_error {p a:ℕ} (hp:2≤p):sat p-row p a=1/(((p:ℚ)-1)*(p:ℚ)^a) := by
  have hpQ:(2:ℚ)≤p:=by exact_mod_cast hp
  have hp1:(p:ℚ)-1≠0:=by linarith
  have hp0:(p:ℚ)≠0:=by linarith
  have hGeom:=geom_sum_mul (p:ℚ) (a+1)
  have hEq:(G p (a+1):ℚ)*((p:ℚ)-1)=(p:ℚ)^(a+1)-1:=by simpa [G] using hGeom
  unfold sat row
  rw [pow_succ] at hEq
  field_simp
  linarith

theorem row_lt_sat {p a:ℕ} (hp:2≤p):row p a<sat p:=by
  have hh:=row_error (a:=a) hp
  have hpQ:(2:ℚ)≤p:=by exact_mod_cast hp
  have hDen:0<((p:ℚ)-1)*(p:ℚ)^a:=mul_pos (by linarith) (pow_pos (by linarith) _)
  have hPos:0<1/(((p:ℚ)-1)*(p:ℚ)^a):=div_pos zero_lt_one hDen
  linarith

theorem row_gt_one {p a:ℕ} (hp:2≤p) (ha:0<a):1<row p a:=by
  have hG:G p (a+1)>p^a:=by have h:=Gpos p a ha;simp [G,sum_range_succ] at h ⊢;omega
  unfold row
  apply (lt_div_iff₀ (by positivity)).2
  simpa only [one_mul] using (show (p:ℚ)^a<(G p (a+1):ℚ) by exact_mod_cast hG)

/-- Rational gap, expressed as a lower bound for the positive difference. -/
theorem gap {u v x y:ℕ} (hv:0<v) (hy:0<y) (h:(u:ℚ)/v<(x:ℚ)/y):
    1/((v:ℚ)*y)≤(x:ℚ)/y-(u:ℚ)/v := by
  have hvQ:0<(v:ℚ):=by exact_mod_cast hv
  have hyQ:0<(y:ℚ):=by exact_mod_cast hy
  have hh:((u:ℚ)*y)<(x:ℚ)*v:=(div_lt_div_iff₀ hvQ hyQ).mp h
  have hhN:u*y<x*v:=by exact_mod_cast hh
  have h1:((u:ℚ)*y)+1≤(x:ℚ)*v:=by exact_mod_cast hhN
  have hEq:(x:ℚ)/y-(u:ℚ)/v=((x:ℚ)*v-u*y)/(v*y):=by field_simp
  rw [hEq]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- If a rational gap has error at most C/t, its parameter t is bounded. -/
theorem gap_budget {v y t C:ℕ} (hv:0<v) (hy:0<y) (ht:0<t)
    (h:1/((v:ℚ)*y)≤(C:ℚ)/t):t≤C*v*y := by
  have hvQ:0<(v:ℚ):=by exact_mod_cast hv
  have hyQ:0<(y:ℚ):=by exact_mod_cast hy
  have htQ:0<(t:ℚ):=by exact_mod_cast ht
  have hh:1*(t:ℚ)≤(C:ℚ)*(v*y):=(div_le_div_iff₀ (mul_pos hvQ hyQ) htQ).mp h
  simpa [mul_assoc] using (show t≤C*(v*y) by exact_mod_cast (show (t:ℚ)≤(C:ℚ)*(v*y) by linarith))

theorem Gsucc_left (r b:ℕ):G r (b+1)=r*G r b+1:=by
  induction b with
  | zero=>simp [G]
  | succ b ih=>
    calc
      _=G r (b+1)+r^(b+1):=Gsucc _ _
      _=r*G r b+1+r^b*r:=by rw [ih,pow_succ]
      _=r*(G r b+r^b)+1:=by ring
      _=_:=by rw [Gsucc r b]

/-- Exact saturation of the smaller prime row by a second prime power
forces the Euclid–Euler perfect shape; this is not a generic source of
useful odd steering. -/
theorem equal_saturation {p r a b:ℕ} (hp:p.Prime) (hr:r.Prime) (ha:0<a) (hb:0<b)
    (hEq:row p a*row r b=sat p):p=2∧b=1∧r=2^(a+1)-1 := by
  have hpQ:(2:ℚ)≤p:=by exact_mod_cast hp.two_le
  have hrQ:(2:ℚ)≤r:=by exact_mod_cast hr.two_le
  have hp0:(p:ℚ)≠0:=by linarith
  have hr0:(r:ℚ)≠0:=by linarith
  have hp1:(p:ℚ)-1≠0:=by linarith
  have hGeom:=G_sub_one p (a+1) hp.pos
  have hGeoQ:((p:ℚ)-1)*(G p (a+1):ℚ)=(p:ℚ)^(a+1)-1:=by
    have hh:=congrArg (fun x:ℕ=>(x:ℚ)) hGeom
    have hpPow:1≤p^(a+1):=pow_pos hp.pos _
    push_cast [Nat.cast_sub hp.pos,Nat.cast_sub hpPow] at hh
    exact hh
  have hCore:((p:ℚ)^(a+1)-1)*(G r (b+1):ℚ)=(p:ℚ)^(a+1)*(r:ℚ)^b:=by
    unfold row sat at hEq
    field_simp at hEq
    rw [pow_succ] at hGeoQ ⊢
    linear_combination hEq-(G r (b+1):ℚ)*hGeoQ
  have hCoreN:(p^(a+1)-1)*G r (b+1)=p^(a+1)*r^b:=by
    have hP:1≤p^(a+1):=pow_pos hp.pos _
    exact_mod_cast hCore
  have hG: G r (b+1)=G r b+r^b:=Gsucc _ _
  have hG1:G r (b+1)=r*G r b+1:=Gsucc_left r b
  have hMul:p^(a+1)*G r b=G r (b+1):=by
    have hpPow:0<p^(a+1):=pow_pos hp.pos _
    have hh:p^(a+1)*G r (b+1)=(p^(a+1)-1)*G r (b+1)+G r (b+1):=by
      calc
        _=((p^(a+1)-1)+1)*G r (b+1):=by congr 1;omega
        _=_:=by ring
    rw [hCoreN,hG,Nat.mul_add] at hh
    omega
  have hOne:G r b∣1:=by
    have hh:p^(a+1)*G r b=r*G r b+1:=hMul.trans hG1
    have hD:G r b∣r*G r b+1:=by rw [←hh];exact dvd_mul_left _ _
    have hh:=Nat.dvd_sub hD (dvd_mul_left (G r b) r)
    simpa using hh
  have hGb:G r b=1:=Nat.dvd_one.mp hOne
  have hb1:b=1:=by
    by_contra! h
    have hB:2≤b:=by omega
    have hGt:1<G r b:=by
      cases b with
      | zero => omega
      | succ j =>
        rw [Gsucc]
        have hJ:0<j:=by omega
        have hG:=Gpos r j hJ
        have hR:r≤r^j:=Nat.le_self_pow (by omega) _
        have h2:=hr.two_le
        omega
    omega
  subst b
  have hrEq:p^(a+1)=r+1:=by
    have h1:G r 1=1:=by simp [G]
    have h2:G r 2=r+1:=by simp [G,sum_range_succ,add_comm]
    simpa [h1,h2] using hMul
  have hrForm:r=p^(a+1)-1:=by omega
  have hp2:p=2:=by
    by_contra hn
    have hp3:3≤p:=by have h:=hp.two_le;omega
    have hD:p-1∣r:=by rw [hrForm,←G_sub_one p (a+1) hp.pos];exact dvd_mul_right _ _
    rcases hr.eq_one_or_self_of_dvd (p-1) hD with h|h
    · omega
    · have hB:p^2≤p^(a+1):=Nat.pow_le_pow_right hp.pos (by omega)
      have hP:p^(a+1)≤p:=by omega
      have hL:p^2≤p:=hB.trans hP
      nlinarith
  exact ⟨hp2,rfl,by simpa [hp2] using hrForm⟩

#print axioms gap_budget
#print axioms equal_saturation
end RankTwoSaturation
