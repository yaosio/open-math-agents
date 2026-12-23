import StockPrimeNecessary
namespace CofundedCompanionCharge
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin DenominatorGrid
set_option maxHeartbeats 10000000

theorem geo_cap {r L:ℕ} (hr:2≤r):G r L<r^L:=by
  have h:=G_sub_one r L (by omega)
  have h1:G r L≤(r-1)*G r L:=by rw [mul_comm];exact Nat.le_mul_of_pos_right _ (by omega)
  have hR:0<r^L:=pow_pos (by omega) _
  omega

theorem sigma_double {r b:ℕ} (hr:2≤r):G r (b+1)≤2*r^b:=by
  have h:=G_sub_one r (b+1) (by omega)
  rw [pow_succ] at h
  have hCoef:r≤2*(r-1):=by omega
  apply Nat.le_of_mul_le_mul_left _ (by omega :0<r-1)
  calc
    _≤r^b*r:=by omega
    _≤r^b*(2*(r-1)):=Nat.mul_le_mul_left _ hCoef
    _=_:=by ring

/-- A single powered companion paid by C times a shifted odd-prime
geometric row cannot return arbitrarily high p-credit. Both the external
cofunding C and receiver length x may be arbitrary; j is the transferred
p-adic credit. This is valid for all companion powers, not just b=1. -/
theorem bound_or_mersenne {p r b C x j:ℕ} (hp:p.Prime) (hr:r.Prime) (hC:0<C) (hx:0<x) (hb:0<b)
    (hPay:r^b∣C*G p (x+j)) (hCredit:p^j∣G r (b+1)) : p^j≤4*C^3*p^x ∨ (p=2∧b=1∧r=2^(x+j)-1) := by
  by_cases hSmall:p^j≤4*C^3*p^x
  · exact Or.inl hSmall
  push Not at hSmall
  let P:=p^j
  let A:=p^x
  let S:=r^b
  have hP:0<P:=pow_pos hp.pos _
  have hA:0<A:=pow_pos hp.pos _
  have hS:0<S:=pow_pos hr.pos _
  have hPA:p^(x+j)=A*P:=pow_add _ _ _
  have hGeo:=G_sub_one p (x+j) hp.pos
  have hDiv:S∣C*(A*P-1):=by
    rw [←hPA,←hGeo,show C*((p-1)*G p (x+j))=(C*G p (x+j))*(p-1) by ring]
    exact dvd_mul_of_dvd_left hPay _
  let t:=C*(A*P-1)/S
  have htEq:t*S=C*(A*P-1):=Nat.div_mul_cancel hDiv
  have hPlus:t*S+C=C*A*P:=by
    rw [htEq]
    have hPos:0<A*P:=Nat.mul_pos hA hP
    calc
      _=C*(A*P-1)+C*1:=by simp
      _=C*(A*P-1+1):=by ring
      _=_:=by rw [show A*P-1+1=A*P by omega];ring
  have hDouble:P≤2*S:=(Nat.le_of_dvd (Gpos r (b+1) (by omega)) hCredit).trans (sigma_double hr.two_le)
  have htBound:t≤2*C*A:=by
    apply Nat.le_of_mul_le_mul_right _ hS
    rw [htEq]
    calc
      _≤C*(A*P):=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _≤C*(A*(2*S)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hDouble)
      _=_:=by ring
  have hRDiv:P∣r^(b+1)-1:=by
    rw [←G_sub_one r (b+1) hr.pos]
    exact dvd_mul_of_dvd_right hCredit _
  have hRmod:1≡r^(b+1) [MOD P]:=(Nat.modEq_iff_dvd' (show 1≤r^(b+1) from pow_pos hr.pos _)).2 hRDiv
  have hPlusR:t*r^(b+1)+C*r=C*A*P*r:=by
    rw [pow_succ,←mul_assoc,show t*r^b=t*S by rfl]
    calc
      _=(t*S+C)*r:=by ring
      _=_:=by rw [hPlus]
  have hD0:P∣C*A*P*r:=by exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hMod0:t*r^(b+1)+C*r≡0 [MOD P]:=Nat.modEq_zero_iff_dvd.mpr (by rwa [hPlusR])
  have hMod:t+C*r≡0 [MOD P]:=(by simpa using (hRmod.mul_left t).add_right (C*r) : t+C*r≡t*r^(b+1)+C*r [MOD P]).trans hMod0
  have hPaid:P∣t+C*r:=Nat.modEq_zero_iff_dvd.mp hMod
  have hLarge:4*C^3*A<P:=hSmall
  have hCC:C≤C^3:=Nat.le_self_pow (by decide) _
  have h2t:2*t<P:=by
    calc
      _≤2*(2*C*A):=Nat.mul_le_mul_left _ htBound
      _=4*C*A:=by ring
      _≤4*C^3*A:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCC)
      _<_:=hLarge
  have hPt:P≤t+C*r:=Nat.le_of_dvd (by have hh:=Nat.mul_pos hC hr.pos;omega) hPaid
  have hPr:P<2*C*r:=by rw [show 2*C*r=2*(C*r) by ring];omega
  by_cases hb1:b=1
  · subst b
    have hG2:G r 2=r+1:=by simp [G,sum_range_succ,add_comm]
    rw [show 1+1=2 by decide,hG2] at hCredit
    have hD2:P∣C*r+C:=by rw [show C*r+C=C*(r+1) by ring];exact dvd_mul_of_dvd_right hCredit _
    have hM2:C*r+C≡0 [MOD P]:=Nat.modEq_zero_iff_dvd.mpr hD2
    have hM3:C*r+t≡C*r+C [MOD P]:=by simpa [add_comm] using hMod.trans hM2.symm
    have htC:t≡C [MOD P]:=Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hM3
    have hCt:C<P:=by
      have hC1:C≤2*C*A:=by exact (by omega :C≤2*C).trans (Nat.le_mul_of_pos_right _ hA)
      have hCA:2*C*A≤4*C^3*A:=by
        calc
          _≤4*C*A:=Nat.mul_le_mul_right _ (by omega)
          _≤_:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCC)
      exact (hC1.trans hCA).trans_lt hLarge
    have htP:t<P:=by omega
    have hTC:t=C:=by simpa [Nat.ModEq,Nat.mod_eq_of_lt htP,Nat.mod_eq_of_lt hCt] using htC
    simp only [S,pow_one] at htEq
    rw [hTC,←hPA] at htEq
    have hRform:r=p^(x+j)-1:=Nat.eq_of_mul_eq_mul_left hC htEq
    have hp2:p=2:=by
      by_contra hne2
      have hp3:3≤p:=by have hh:=hp.two_le;omega
      have hD:p-1∣r:=by rw [hRform,←hGeo];exact dvd_mul_right _ _
      rcases hr.eq_one_or_self_of_dvd (p-1) hD with h|h
      · omega
      · have hJ:0<j:=by
          by_contra! hh
          have hh0:j=0:=by omega
          have hP1:P=1:=by unfold P;rw [hh0,pow_zero]
          have hc3:0<C^3:=pow_pos hC _
          have hBig:4≤4*C^3*A:=(Nat.le_mul_of_pos_right _ hc3).trans (Nat.le_mul_of_pos_right _ hA)
          omega
        have hP2:p^2≤p^(x+j):=Nat.pow_le_pow_right hp.pos (by omega)
        rw [hRform] at h
        have hPP:p^(x+j)≤p:=by omega
        have hContr:p^2≤p:=hP2.trans hPP
        nlinarith
    exact Or.inr ⟨hp2,rfl,by simpa [hp2] using hRform⟩
  · have hb2:2≤b:=by omega
    have hRs:r^2≤S:=Nat.pow_le_pow_right hr.pos hb2
    have hStock:S<C*(A*P):=by
      have hh:=Nat.le_of_dvd (Nat.mul_pos hC (Gpos _ _ (by omega))) hPay
      have hh2:=Nat.mul_lt_mul_of_pos_left (geo_cap hp.two_le (L:=x+j)) hC
      rw [hPA] at hh2
      exact hh.trans_lt hh2
    have hSq:P*P<(2*C*r)*(2*C*r):= (Nat.mul_lt_mul_of_pos_right hPr hP).trans_le (Nat.mul_le_mul_left _ hPr.le)
    have hSq2:P*P<(4*C^3*A)*P:=by
      calc
        _<(2*C*r)*(2*C*r):=hSq
        _=4*C^2*r^2:=by ring
        _≤4*C^2*S:=Nat.mul_le_mul_left _ hRs
        _≤4*C^2*(C*(A*P)):=Nat.mul_le_mul_left _ hStock.le
        _=_:=by ring
    exact False.elim ((not_lt_of_ge hLarge.le) (Nat.lt_of_mul_lt_mul_right hSq2))

theorem bound {p r b C x j:ℕ} (hp:p.Prime) (hp3:3≤p) (hr:r.Prime) (hC:0<C) (hx:0<x) (hb:0<b)
    (hPay:r^b∣C*G p (x+j)) (hCredit:p^j∣G r (b+1)) :p^j≤4*C^3*p^x:=by
  rcases bound_or_mersenne hp hr hC hx hb hPay hCredit with h|⟨he,_,_⟩
  · exact h
  · omega

#print axioms bound_or_mersenne
#print axioms bound
end CofundedCompanionCharge
