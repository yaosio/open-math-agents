import PooledAdditiveMenu
namespace RankThreeSaturationHigh
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicBlockWalk RankTwoSaturation
set_option maxHeartbeats 14000000

/-- Three-row saturation core, with the first two row lengths
encoded by A=2^(a+1) and B=r^(b+1). -/
def Core (A B s c:ℕ):Prop := (A-1)*(B-1)*G s (c+1)=A*B*s^c

theorem geom_coprime_pow {s c j:ℕ} (hs:s.Prime) (hc:0<c) : (G s c).Coprime (s^j):=
  ((hs.coprime_iff_not_dvd).mpr (own_not_dvd hs.one_lt hc)).symm.pow_right _

theorem core_dvd {A B s c:ℕ} (hs:s.Prime) (h:Core A B s c):G s (c+1)∣A*B:=by
  have hD:G s (c+1)∣(A*B)*s^c:=by rw [←h];exact dvd_mul_left _ _
  exact (geom_coprime_pow hs (Nat.succ_pos c)).dvd_of_dvd_mul_right hD

theorem core_small {A B s c:ℕ} (hs:s.Prime) (hA:4≤A) (hB:4≤B)
    (hc:0<c) (h:Core A B s c):
    (A+B-1)*(s-1)<(A-1)*(B-1)∧(A-1)*(B-1)≤(A+B-1)*s:=by
  let D:=A+B-1
  let C:=(A-1)*(B-1)
  have hP:0<s^c:=pow_pos hs.pos _
  have hC:0<C:=Nat.mul_pos (by omega) (by omega)
  have hD:0<D:=by unfold D;omega
  have hAB:A*B=C+D:=by
    have ha:A-1+1=A:=by omega
    have hb:B-1+1=B:=by omega
    have hd:D=(A-1)+(B-1)+1:=by unfold D;omega
    unfold C
    rw [hd]
    calc
      A*B=(A-1+1)*(B-1+1):=by rw [ha,hb]
      _=_:=by ring
  have hEq:C*G s c=D*s^c:=by
    unfold Core at h
    change C*G s (c+1)=A*B*s^c at h
    rw [Gsucc,hAB,Nat.mul_add,Nat.add_mul] at h
    omega
  have hG:(s-1)*G s c=s^c-1:=G_sub_one s c hs.one_lt.le
  constructor
  · apply Nat.lt_of_mul_lt_mul_right
    calc
      (D*(s-1))*s^c=(s-1)*(D*s^c):=by ring
      _=(s-1)*(C*G s c):=by rw [hEq]
      _=C*(s^c-1):=by rw [←hG];ring
      _<C*s^c:=Nat.mul_lt_mul_of_pos_left (by omega) hC
  · have hG':s^c≤s*G s c:=by
      cases c with
      | zero=>omega
      | succ c =>
        rw [Gsucc,pow_succ]
        nlinarith
    apply Nat.le_of_mul_le_mul_right _ hP
    calc
      C*s^c≤C*(s*G s c):=Nat.mul_le_mul_left _ hG'
      _=s*(C*G s c):=by ring
      _=(D*s)*s^c:=by rw [hEq];ring

/-- If one saturation length dwarfs the other, the third prime is
forced to be one less than the smaller length. -/
theorem extreme {A B s c:ℕ} (hs:s.Prime) (hA:4≤A) (hB:4≤B)
    (hc:0<c) (h:Core A B s c) (hBig:B^2<A):s=B-1:=by
  obtain ⟨h1,h2⟩:=core_small hs hA hB hc h
  let D:=A+B-1
  let C:=(A-1)*(B-1)
  have hD:0<D:=by unfold D;omega
  have hLo:D*(B-2)<C:=by
    unfold D C
    zify [show 1≤A by omega,show 2≤B by omega,show 1≤B by omega,show 1≤A+B by omega] at hBig ⊢
    nlinarith
  have hHi:C<D*(B-1):=by
    unfold D C
    zify [show 1≤A by omega,show 1≤B by omega,show 1≤A+B by omega]
    nlinarith
  by_contra hNo
  rcases lt_or_gt_of_ne hNo with hh|hh
  · have hh':s≤B-2:=by omega
    have hh1:D*s≤D*(B-2):=Nat.mul_le_mul_left _ hh'
    change C≤D*s at h2
    omega
  · have hh':B-1≤s-1:=by omega
    have hh1:D*(B-1)≤D*(s-1):=Nat.mul_le_mul_left _ hh'
    change D*(s-1)<C at h1
    omega

theorem extreme_other {A B s c:ℕ} (hs:s.Prime) (hA:4≤A) (hB:4≤B)
    (hc:0<c) (h:Core A B s c) (hBig:A^2<B):s=A-1:=by
  have hSwap:Core B A s c:=by unfold Core at *;simpa [mul_comm] using h
  exact extreme hs hB hA hc hSwap hBig

/-- For a third exponent at least four, the Mersenne-like extreme
s=A−1 is impossible: a geometric sum of length c−1 would divide s+1. -/
theorem no_minus_one {A B s c:ℕ} (hs:s.Prime) (hA:4≤A) (hB:4≤B)
    (hc:4≤c) (h:Core A B s c):s≠A-1:=by
  intro he
  have hA':A=s+1:=by omega
  have hC0:0<c-1:=by omega
  have hPow:s^c=s*s^(c-1):=by rw [←pow_succ'];congr 1;omega
  have hG:G s (c+1)=G s (c-1)+(s+1)*s^(c-1):=by
    rw [show c+1=(c-1+1)+1 by omega,Gsucc,Gsucc,show c-1+1=c by omega,hPow]
    ring
  unfold Core at h
  rw [hA',show s+1-1=s by omega,hPow] at h
  have hCancel:s*((B-1)*G s (c+1))=s*((s+1)*B*s^(c-1)):=by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  have hE:=Nat.eq_of_mul_eq_mul_left hs.pos hCancel
  rw [hG,Nat.mul_add] at hE
  have hCore:(B-1)*G s (c-1)=(s+1)*s^(c-1):=by
    have h1:B=(B-1)+1:=by omega
    nlinarith
  have hDiv:G s (c-1)∣(s+1)*s^(c-1):=by rw [←hCore];exact dvd_mul_left _ _
  have hSmall:G s (c-1)≤s+1:=Nat.le_of_dvd (Nat.succ_pos _) ((geom_coprime_pow hs hC0).dvd_of_dvd_mul_right hDiv)
  have hLow:s^2≤G s (c-1):=by
    obtain ⟨j,hj⟩:∃j:ℕ,c-1=j+1:=⟨c-2,by omega⟩
    rw [hj,Gsucc]
    have hh:s^2≤s^j:=Nat.pow_le_pow_right hs.pos (by omega)
    omega
  have hs2:=hs.two_le
  nlinarith

theorem min_le_four {A B s c:ℕ} (hs:s.Prime) (hA:4≤A) (hB:4≤B)
    (hc:0<c) (h:Core A B s c):min A B≤4*s:=by
  obtain ⟨_,h2⟩:=core_small hs hA hB hc h
  let m:=min A B
  change m≤4*s
  have hL:9*(A*B)≤16*((A-1)*(B-1)):=by
    have hh:=Nat.mul_le_mul (show 3*A≤4*(A-1) by omega) (show 3*B≤4*(B-1) by omega)
    nlinarith
  rcases le_total A B with hL1|hL1
  · rw [show m=A from min_eq_left hL1]
    have h3:(A+B-1)*s≤(2*B)*s:=Nat.mul_le_mul_right s (by omega)
    have hh:9*A*B≤32*s*B:=by nlinarith
    have hB0:0<B:=by omega
    have hCancel:=Nat.le_of_mul_le_mul_right hh hB0
    omega
  · rw [show m=B from min_eq_right hL1]
    have h3:(A+B-1)*s≤(2*A)*s:=Nat.mul_le_mul_right s (by omega)
    have hh:9*B*A≤32*s*A:=by nlinarith
    have hA0:0<A:=by omega
    have hCancel:=Nat.le_of_mul_le_mul_right hh hA0
    omega

/-- Any exact three-row saturation with odd B and odd third prime,
third exponent c≥4, has both saturation lengths bounded by 65536.
This isolates c=1,2,3 instead of an unbounded moving exponent. -/
theorem high_exponent_bound {A B s c:ℕ} (hs:s.Prime) (hs2:s≠2)
    (hA:4≤A) (hB:4≤B) (hOdd:Odd B) (hc:4≤c) (h:Core A B s c):
    A≤65536∧B≤65536∧s≤64:=by
  have hc0:0<c:=by omega
  have hAB:A≤B^2:=by
    by_contra! hh
    have he:=extreme hs hA hB hc0 h hh
    have hO:=Nat.odd_iff.mp hOdd
    have hS:=hs.eq_two_or_odd.resolve_left hs2
    omega
  have hBA:B≤A^2:=by
    by_contra! hh
    exact no_minus_one hs hA hB hc h (extreme_other hs hA hB hc0 h hh)
  let m:=min A B
  have hM:4≤m:=by unfold m;omega
  have hProd:A*B≤m^3:=by
    rcases le_total A B with hL|hL
    · have hm:m=A:=min_eq_left hL
      rw [hm,pow_succ,pow_two]
      simpa [mul_comm,pow_two] using Nat.mul_le_mul_left A hBA
    · have hm:m=B:=min_eq_right hL
      rw [hm,pow_succ,pow_two]
      simpa [mul_comm,pow_two] using Nat.mul_le_mul_left B hAB
  obtain ⟨h1,h2⟩:=core_small hs hA hB hc0 h
  have hMlo:m≤4*s:=min_le_four hs hA hB hc0 h
  have hS4:s^4≤A*B:=by
    have hS0:0<s:=hs.pos
    have hPow:s^4≤s^c:=Nat.pow_le_pow_right hs.pos hc
    have hG:s^c≤G s (c+1):=by rw [Gsucc];omega
    exact hPow.trans (hG.trans (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (core_dvd hs h)))
  have hM4:m^4≤256*m^3:=by
    calc
      m^4≤(4*s)^4:=Nat.pow_le_pow_left hMlo _
      _=256*s^4:=by ring
      _≤256*(A*B):=Nat.mul_le_mul_left _ hS4
      _≤256*m^3:=Nat.mul_le_mul_left _ hProd
  have hMcap:m≤256:=by
    rw [pow_succ] at hM4
    exact Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using hM4) (pow_pos (by omega :0<m) _)
  have hMax:A≤65536∧B≤65536:=by
    rcases le_total A B with hL|hL
    · have hm:m=A:=min_eq_left hL
      rw [hm] at hMcap
      have hh:=Nat.pow_le_pow_left hMcap 2
      norm_num at hh
      omega
    · have hm:m=B:=min_eq_right hL
      rw [hm] at hMcap
      have hh:=Nat.pow_le_pow_left hMcap 2
      norm_num at hh
      omega
  have hsCap:s≤64:=by
    have hP:s^4≤m^3:=hS4.trans hProd
    by_contra! hh
    have hh1:=Nat.pow_le_pow_left (show 65≤s by omega) 4
    have hh2:=Nat.pow_le_pow_left hMcap 3
    norm_num at hh1 hh2
    omega
  exact ⟨hMax.1,hMax.2,hsCap⟩

/-- The ratio-saturation equation is precisely Core for the
two full saturation lengths A and B. -/
theorem core_of_ratio {r s a b c:ℕ} (hr:r.Prime) (hs:s.Prime)
    (h:row 2 a*row r b*row s c=sat 2*sat r):
    Core (2^(a+1)) (r^(b+1)) s c:=by
  have hrQ:(2:ℚ)≤r:=by exact_mod_cast hr.two_le
  have hsQ:(2:ℚ)≤s:=by exact_mod_cast hs.two_le
  have hR0:(r:ℚ)≠0:=by linarith
  have hS0:(s:ℚ)≠0:=by linarith
  have hR1:(r:ℚ)-1≠0:=by linarith
  have hG2:(G 2 (a+1):ℚ)=(2:ℚ)^(a+1)-1:=by
    have hh:=congrArg (fun n:ℕ=>(n:ℚ)) (G_sub_one 2 (a+1) (by decide))
    push_cast [Nat.cast_sub (by positivity :0<(2:ℕ)^(a+1))] at hh
    norm_num at hh
    exact hh
  have hGR:((r:ℚ)-1)*(G r (b+1):ℚ)=(r:ℚ)^(b+1)-1:=by
    have hh:=congrArg (fun n:ℕ=>(n:ℚ)) (G_sub_one r (b+1) hr.pos)
    push_cast [Nat.cast_sub hr.pos,Nat.cast_sub (pow_pos hr.pos b.succ)] at hh
    exact hh
  have hC:((2:ℚ)^(a+1)-1)*((r:ℚ)^(b+1)-1)*(G s (c+1):ℚ)=
      (2:ℚ)^(a+1)*(r:ℚ)^(b+1)*(s:ℚ)^c:=by
    unfold row sat at h
    rw [←hG2,←hGR]
    field_simp at h
    rw [pow_succ,pow_succ]
    linear_combination h
  unfold Core
  apply Nat.cast_injective (R:=ℚ)
  push_cast [Nat.cast_sub (pow_pos (by decide :0<(2:ℕ)) (a+1)),Nat.cast_sub (pow_pos hr.pos (b+1))]
  exact hC

#print axioms core_of_ratio
#print axioms high_exponent_bound
end RankThreeSaturationHigh
