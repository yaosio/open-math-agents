import RankThreeSaturationHigh
namespace RankThreeSaturationCubic
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open RankThreeSaturationHigh
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000

def den (s k:ℕ):ℕ:=k*s^2+k*s+k-1
def num (s k:ℕ):ℕ:=(s+k-1)*(s^3+s^2+s+1)
def quo (s k:ℕ):ℕ:=k^2*s+k*(s^2-s)+1
def rem (s k:ℕ):ℕ:=(k-1)*(k^2+2*k*s-1)

theorem cubic_equation {s k M:ℕ} (hs:3≤s) (hk:0<k) (hM:4≤M)
    (h:Core (s+k) M s 3):den s k*M=num s k:=by
  have hG:G s 4=s^3+s^2+s+1:=by simp [G,Finset.sum_range_succ];ring
  unfold Core at h
  rw [hG] at h
  unfold den num
  zify [show 1≤s+k by omega,show 1≤M by omega,show 1≤k*s^2+k*s+k by omega] at h ⊢
  linear_combination h

theorem polynomial_remainder {s k:ℕ} (hs:3≤s) (hk:0<k):
    k^2*num s k=den s k*quo s k+rem s k:=by
  unfold num den quo rem
  have hS:s≤s^2:=by nlinarith
  have hK:1≤k^2+2*k*s:=by nlinarith
  zify [show 1≤s+k by omega,show 1≤k*s^2+k*s+k by omega,hS,show 1≤k by omega,hK]
  ring

theorem remainder_small {s k:ℕ} (hs:3≤s) (hk:2≤k) (hLarge:3*k≤s):
    0<rem s k∧rem s k<den s k:=by
  have hk0:0<k:=by omega
  have h1:k^2+2*k*s<s^2:=by
    have hh:=Nat.mul_le_mul_right s hLarge
    have hh2:=Nat.mul_le_mul_right k hLarge
    nlinarith
  have h2:0<k^2+2*k*s-1:=by have hh:=Nat.pow_le_pow_left hk 2;norm_num at hh;omega
  have h3:0<k-1:=by omega
  refine ⟨Nat.mul_pos h3 h2,?_⟩
  unfold rem den
  calc
    (k-1)*(k^2+2*k*s-1)≤k*(k^2+2*k*s):=Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    _<k*s^2:=Nat.mul_lt_mul_of_pos_left h1 hk0
    _≤k*s^2+k*s+k-1:=by omega

theorem k_from_cubic {A B s:ℕ} (hs:s.Prime) (hA:4≤A) (hB:4≤B) (h:Core A B s 3):
    ∃ m M k:ℕ,m=min A B∧M=max A B∧m=s+k∧0<k∧k≤65∧Core m M s 3:=by
  let m:=min A B
  let M:=max A B
  have hm:4≤m:=by unfold m;omega
  have hM:4≤M:=by unfold M;omega
  have hSwap:Core m M s 3:=by
    rcases le_total A B with hL|hL
    · unfold m M;simpa [min_eq_left hL,max_eq_right hL] using h
    · unfold m M Core;rw [min_eq_right hL,max_eq_left hL];unfold Core at h;simpa [mul_comm] using h
  let D:=m+M-1
  let K:=(m-1)*(M-1)
  have hD:0<D:=by unfold D;omega
  have hDM:M≤D:=by unfold D;omega
  obtain ⟨hLo,hHi⟩:=core_small hs hm hM (by decide :0<(3:ℕ)) hSwap
  have hProd:D*(m-1)=K+m*(m-1):=by
    unfold D K
    zify [show 1≤m by omega,show 1≤M by omega,show 1≤m+M by omega]
    ring
  have hSL:s<m:=by
    by_contra! hh
    have hA':m-1≤s-1:=Nat.sub_le_sub_right hh _
    have hB':D*(m-1)≤D*(s-1):=Nat.mul_le_mul_left D hA'
    change D*(s-1)<K at hLo
    rw [hProd] at hB'
    omega
  let k:=m-s
  have hk:0<k:=by unfold k;omega
  have hMk:m=s+k:=by unfold k;omega
  have hS3:s^3≤m*M:=by
    have hG:s^3≤G s 4:=by rw [Gsucc];omega
    exact hG.trans (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (core_dvd hs hSwap))
  have hMlo:m≤4*s:=min_le_four (A:=A) (B:=B) hs hA hB (by decide :0<(3:ℕ)) h
  have hM2:m^2≤64*M:=by
    have h3:m^3≤(4*s)^3:=Nat.pow_le_pow_left hMlo _
    have h4:m^3≤64*(m*M):=by calc
      _≤(4*s)^3:=h3
      _=64*s^3:=by ring
      _≤_:=Nat.mul_le_mul_left _ hS3
    apply Nat.le_of_mul_le_mul_left _ (by omega :0<m)
    simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using h4
  have hHi':K≤D*s:=hHi
  have hStep:D*(m-1)≤D*s+m*(m-1):=by rw [hProd];omega
  have hSplit:D*(m-1)=D*(k-1)+D*s:=by
    have hh:m-1=(k-1)+s:=by omega
    rw [hh,Nat.mul_add]
  rw [hSplit] at hStep
  have hKBound:D*(k-1)≤m*(m-1):=by omega
  have hKBound':D*(k-1)≤64*D:=hKBound.trans (by
    calc
      m*(m-1)≤m^2:=by rw [pow_two];exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _≤64*M:=hM2
      _≤64*D:=Nat.mul_le_mul_left _ hDM)
  have hkB:k≤65:=by
    have hh:D*(k-1)≤D*64:=by simpa only [Nat.mul_comm 64 D] using hKBound'
    have hhh:=Nat.le_of_mul_le_mul_left hh hD
    omega
  exact ⟨m,M,k,rfl,rfl,hMk,hk,hkB,hSwap⟩

/-- Reducing the cubic saturation to a quadratic denominator
makes every potential solution fall in a small finite box. -/
theorem cubic_small {A B s:ℕ} (hs:s.Prime) (hs2:s≠2)
    (hA:4≤A) (hB:4≤B) (_hEven:Even A) (hOdd:Odd B)
    (h:Core A B s 3):
    ∃ k:ℕ,2≤k∧k≤65∧s<195∧den s k∣num s k∧den s k*(s+k)≤num s k:=by
  obtain ⟨m,M,k,hm,hM,hMk,hk,hKB,hCore⟩:=k_from_cubic hs hA hB h
  have hm4:4≤m:=by rw [hm];omega
  have hM4:4≤M:=by rw [hM];omega
  have hMge:m≤M:=by rw [hm,hM];omega
  have hs3:3≤s:=by have:=hs.two_le;omega
  rw [hMk] at hCore
  have hEq:=cubic_equation hs3 hk hM4 hCore
  have hk2:2≤k:=by
    by_contra! h1
    have he:k=1:=by omega
    subst k
    simp [den,num] at hEq
    have hE:(s^2+s)*M=(s^2+s)*(s^2+1):=by
      convert hEq using 1; ring
    have hM' := Nat.eq_of_mul_eq_mul_left (by positivity :0<s^2+s) hE
    have hsO:=hs.eq_two_or_odd.resolve_left hs2
    have hmEven:Even m:=by rw [hMk];exact even_iff_two_dvd.mpr (by omega)
    have hOddSq:(s^2)%2=1:=by rw [Nat.pow_mod,hsO]
    have hMEven:Even M:=by rw [hM'];exact even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero (by omega))
    rcases le_total A B with hL|hL
    · have hB':M=B:=by rw [hM,max_eq_right hL]
      rw [hB'] at hMEven
      exact (Nat.not_even_iff_odd.mpr hOdd) hMEven
    · have hB':m=B:=by rw [hm,min_eq_right hL]
      rw [hB'] at hmEven
      exact (Nat.not_even_iff_odd.mpr hOdd) hmEven
  have hD:den s k∣num s k:=hEq ▸ dvd_mul_right _ _
  have hLt:s<3*k:=by
    by_contra! hh
    have hRem:=remainder_small hs3 hk2 hh
    have hId:=polynomial_remainder hs3 hk
    have h1:den s k∣k^2*num s k:=dvd_mul_of_dvd_right hD _
    have h2:den s k∣rem s k:=by
      rw [hId] at h1
      have h3:=Nat.dvd_sub h1 (dvd_mul_right (den s k) (quo s k))
      simpa using h3
    exact (not_le_of_gt hRem.2) (Nat.le_of_dvd hRem.1 h2)
  refine ⟨k,hk2,hKB,by omega,hD,?_⟩
  rw [←hMk,←hEq]
  exact Nat.mul_le_mul_left _ hMge

#print axioms cubic_small
end RankThreeSaturationCubic
