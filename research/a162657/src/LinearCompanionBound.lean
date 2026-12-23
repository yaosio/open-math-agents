import SCCRankBound
namespace LinearCompanionBound
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 10000000

/-- Exact debt constraints for a two-prime bank, irrespective of which
prime factors of the stock provide the external payments. -/
theorem pair_debts {F p r a b:ℕ} (hF:0<F) (hp:p.Prime) (hr:r.Prime) (hne:p≠r)
    (hPay:Den (p^a*r^b)∣F):p^a∣F*G r (b+1) ∧ r^b∣F*G p (a+1):=by
  have hC: (p^a).Coprime (r^b):=((Nat.coprime_primes hp hr).mpr hne).pow _ _
  have hp0:0<p^a:=pow_pos hp.pos _
  have hr0:0<r^b:=pow_pos hr.pos _
  have hD:p^a*r^b∣F*sig (p^a*r^b):=(ResidualPoweredCoupon.paid_iff (Nat.mul_pos hp0 hr0) hF).mp hPay
  rw [sigmul hC,gpow hp,gpow hr] at hD
  have hOwnP:(p^a).Coprime (G p (a+1)):=((hp.coprime_iff_not_dvd.mpr (own_not_dvd hp.one_lt (by omega))).pow_left _)
  have hOwnR:(r^b).Coprime (G r (b+1)):=((hr.coprime_iff_not_dvd.mpr (own_not_dvd hr.one_lt (by omega))).pow_left _)
  constructor
  · apply hOwnP.dvd_of_dvd_mul_right
    have hh:(p^a)∣F*(G p (a+1)*G r (b+1)):=(dvd_mul_right _ _).trans hD
    convert hh using 1;ring
  · apply hOwnR.dvd_of_dvd_mul_right
    have hh:(r^b)∣F*(G p (a+1)*G r (b+1)):=(dvd_mul_left _ _).trans hD
    convert hh using 1;ring

/-- If the second prime occurs to exponent one, a paid two-prime block
with very large first exponent must be a Mersenne perfect block. Unlike
single-source bounds, r may be paid jointly by F and G_p(a+1). -/
theorem large_linear_companion {F p r a:ℕ} (hF:0<F) (hp:p.Prime) (hr:r.Prime) (hne:p≠r)
    (hPay:Den (p^a*r)∣F) (hLarge:2*p*F^2 < p^(a-v p F)):
    p=2 ∧ r=2^(a+1)-1 := by
  have hPay':Den (p^a*r^1)∣F:=by simpa using hPay
  obtain ⟨hP,hR⟩:=pair_debts hF hp hr hne hPay'
  have hG2:G r 2=r+1:=by simp [G,sum_range_succ,add_comm]
  rw [show 1+1=2 by decide,hG2] at hP
  simp only [pow_one] at hR
  let d:=v p F
  let L:=p^(a-d)
  have hL:2*p*F^2<L:=hLarge
  have hL0:0<L:=pow_pos hp.pos _
  have ha:d<a:=by
    by_contra! hh
    have h1:L=1:=by unfold L;rw [Nat.sub_eq_zero_of_le hh,pow_zero]
    have hf2:1≤F^2:=pow_pos hF _
    rw [h1] at hL
    nlinarith [hp.two_le]
  have hPow:2≤L:=by
    have hh:2≤2*p*F^2:=by
      have hp2:=hp.two_le
      have hF2:1≤F^2:=pow_pos hF _
      exact (by omega :2≤2*p).trans (Nat.le_mul_of_pos_right _ hF2)
    omega
  have hVa:a≤v p F+v p (r+1):=by
    have hh: a≤v p (F*(r+1)):=(hp.pow_dvd_iff_le_factorization (Nat.mul_pos hF (Nat.succ_pos r)).ne').mp hP
    rwa [v_mul hF (Nat.succ_pos r)] at hh
  have hLd:L∣r+1:=(hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr (by change a-d≤v p (r+1);unfold d;omega)
  have hLr:L≤r+1:=Nat.le_of_dvd (Nat.succ_pos r) hLd
  have h2r:L≤2*r:=by have hr1:=hr.two_le;omega
  have hd:p^d≤F:=Nat.le_of_dvd hF ((hp.pow_dvd_iff_le_factorization hF.ne').mpr (by rfl))
  have hPowEq:p^(a+1)=p^(d+1)*L:=by unfold L;rw [←pow_add];congr 1;omega
  let c:=F*G p (a+1)/r
  have hc:c*r=F*G p (a+1):=Nat.div_mul_cancel hR
  let t:=(p-1)*c
  have hGeom:=G_sub_one p (a+1) hp.pos
  have htr:t*r=F*(p^(a+1)-1):=by
    unfold t
    rw [mul_assoc,hc,show (p-1)*(F*G p (a+1))=F*((p-1)*G p (a+1)) by ring,hGeom]
  have hPpow:p^(a+1)≤p*F*L:=by rw [hPowEq,pow_succ,mul_comm (p^d) p];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
  have htrlt:t*r<p*F^2*L:=by
    rw [htr]
    have hPP:0<p^(a+1):=pow_pos hp.pos _
    have hlt:F*(p^(a+1)-1)<F*p^(a+1):=Nat.mul_lt_mul_of_pos_left (by omega) hF
    exact hlt.trans_le (by
      calc
        F*p^(a+1)≤F*(p*F*L):=Nat.mul_le_mul_left _ hPpow
        _=_:=by ring)
  have ht:t<2*p*F^2:=by
    by_contra! h
    have h1:2*p*F^2*r≤t*r:=Nat.mul_le_mul_right _ h
    have h2:p*F^2*L≤p*F^2*(2*r):=Nat.mul_le_mul_left _ h2r
    have h3:2*p*F^2*r=p*F^2*(2*r):=by ring
    omega
  have hFL:F<L:=by
    have h1:F≤F^2:=Nat.le_self_pow (by decide) _
    have h2:F^2≤2*p*F^2:=by rw [mul_comm (2*p) (F^2)];exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) hp.pos)
    exact (h1.trans h2).trans_lt hL
  have htL:t<L:=ht.trans hL
  have hPL:L∣p^(a+1):=by rw [hPowEq];exact dvd_mul_left _ _
  have hIdentity:t*(r+1)+F=F*p^(a+1)+t:=by
    have hpos:0<p^(a+1):=pow_pos hp.pos _
    have hh:F*(p^(a+1)-1)+F=F*p^(a+1):=by
      calc
        _ = F*(p^(a+1)-1)+F*1:=by simp
        _ = F*(p^(a+1)-1+1):=by ring
        _ = _ := by congr 1;omega
    rw [Nat.mul_add,htr,mul_one]
    omega
  have hMod:=congrArg (fun x:ℕ=>x%L) hIdentity
  have h1:(t*(r+1))%L=0:=Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hLd _)
  have h2:(F*p^(a+1))%L=0:=Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hPL _)
  rw [Nat.add_mod (t*(r+1)),Nat.add_mod (F*p^(a+1)),h1,h2,zero_add,zero_add,Nat.mod_mod,Nat.mod_mod,Nat.mod_eq_of_lt hFL,Nat.mod_eq_of_lt htL] at hMod
  have hRform:r=p^(a+1)-1:=by rw [←hMod] at htr;exact Nat.eq_of_mul_eq_mul_left hF htr
  have hp2:p=2:=by
    by_contra hne2
    have hp3:3≤p:=by have h:=hp.two_le;omega
    have hd:p-1∣r:=by rw [hRform,←hGeom];exact dvd_mul_right _ _
    have hD:=hr.eq_one_or_self_of_dvd (p-1) hd
    rcases hD with h|h
    · omega
    · have he:p≤p^(a+1):=Nat.le_self_pow (by omega) p
      have ha0:0<a:=by omega
      have hB:p^2≤p^(a+1):=Nat.pow_le_pow_right hp.pos (by omega)
      rw [hRform] at h
      have hP:p^(a+1)≤p:=by omega
      have hh:p^2≤p:=hB.trans hP
      nlinarith
  exact ⟨hp2,by simpa [hp2] using hRform⟩

#print axioms pair_debts
#print axioms large_linear_companion
end LinearCompanionBound
