import RankThreeSaturationLinear
namespace RankThreeLinearClassification
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open RankThreeSaturationHigh RankThreeSaturationLinear
set_option maxHeartbeats 19000000
set_option maxRecDepth 20000

theorem odd_div_power_two {n k:ℕ} (hn:Odd n) (h:n∣2^k):n=1:=by
  obtain ⟨i,_,hi⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp h
  by_cases h0:i=0
  · simp [h0] at hi;exact hi
  · have hEven:2∣n:=hi.symm ▸ dvd_pow_self 2 h0
    exact False.elim ((Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hEven))

/-- A Mersenne power cannot be a nontrivial power of an odd prime
(or even of an arbitrary odd integer greater than one). -/
theorem no_mersenne_power {r j u:ℕ} (hr:3≤r) (hrO:Odd r) (hj:2≤j) (hu:2≤u):
    r^j+1≠2^u:=by
  intro he
  rcases Nat.even_or_odd j with hEven|hOdd
  · obtain ⟨k,hk⟩:=hEven
    have hXO:Odd (r^k):=hrO.pow
    have hMod:(r^k)^2%4=1:=by
      have h1:=Nat.odd_iff.mp hXO
      rw [Nat.pow_mod]
      have h2:(r^k)%4=1∨(r^k)%4=3:=by omega
      rcases h2 with h|h <;> simp [h]
    have h4:4∣2^u:=by simpa using Nat.pow_dvd_pow 2 hu
    have hh:=Nat.mod_eq_zero_of_dvd (he ▸ h4 :4∣r^j+1)
    rw [show j=k*2 by omega,pow_mul,Nat.add_mod,hMod] at hh
    contradiction
  · obtain ⟨k,hk⟩:=hOdd
    have hk0:0<k:=by omega
    let C:=1+r*(r-1)*G (r^2) k
    have hFac:r^j+1=(r+1)*C:=by
      rw [hk,show 2*k+1=k*2+1 by omega,pow_succ,pow_mul]
      have hG:=G_sub_one (r^2) k (by nlinarith :1≤r^2)
      have hK:1≤(r^2)^k:=pow_pos (by nlinarith :0<r^2) k
      unfold C
      zify [show 1≤r by omega,show 1≤r^2 by nlinarith,hK] at hG ⊢
      linear_combination -(r:ℤ)*hG
    have hC:Odd C:=by
      have hE:Even (r-1):=by rw [Nat.even_iff];have hh:=Nat.odd_iff.mp hrO;omega
      have hEven:Even (r*(r-1)*G (r^2) k):=(hE.mul_left r).mul_right _
      unfold C
      rw [Nat.odd_iff,Nat.add_mod]
      have hh:=Nat.even_iff.mp hEven
      rw [hh]
    have hGt:1<C:=by unfold C;have hh:0<r*(r-1)*G (r^2) k:=Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Gpos _ _ hk0);omega
    have hD:C∣2^u:=by rw [←he,hFac];exact dvd_mul_left _ _
    exact (ne_of_gt hGt) (odd_div_power_two hC hD)

/-- A nontrivial odd prime power one more than a power of two
must be 3²=9. -/
theorem fermat_prime_power {r w i:ℕ} (hr:r.Prime) (hr2:r≠2) (hw:2≤w)
    (h:r^w-1=2^i):r=3∧w=2:=by
  have hrO:=hr.odd_of_ne_two hr2
  rcases Nat.even_or_odd w with hEven|hOdd
  · obtain ⟨k,hk⟩:=hEven
    have hk0:0<k:=by omega
    let X:=r^k
    have hX:3≤X:=by have hh:=hr.two_le;exact (by omega :3≤r).trans (Nat.le_self_pow hk0.ne' r)
    have hXO:Odd X:=hrO.pow
    have hFac:r^w-1=(X-1)*(X+1):=by
      rw [show w=k*2 by omega,pow_mul]
      change X^2-1=(X-1)*(X+1)
      zify [show 1≤X by omega,show 1≤X^2 by nlinarith]
      ring
    have hD1:X-1∣2^i:=by rw [←h,hFac];exact dvd_mul_right _ _
    have hD2:X+1∣2^i:=by rw [←h,hFac];exact dvd_mul_left _ _
    obtain ⟨e,_,he⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp hD1
    obtain ⟨f,_,hf⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp hD2
    have hE:e<f:=by
      by_contra! hNo
      have hh:=Nat.pow_le_pow_right (by decide :0<(2:ℕ)) hNo
      omega
    have he2:¬2≤e:=by
      intro hh
      have h4a:4∣X-1:=by rw [he];simpa using Nat.pow_dvd_pow 2 hh
      have h4b:4∣X+1:=by rw [hf];simpa using Nat.pow_dvd_pow 2 (hh.trans hE.le)
      have hh:=Nat.dvd_sub h4b h4a
      rw [show X+1-(X-1)=2 by omega] at hh
      exact (by decide :¬4∣(2:ℕ)) hh
    have he1:e=1:=by
      by_contra hNo
      have he0:e=0:=by omega
      rw [he0,pow_zero] at he;omega
    rw [he1,pow_one] at he
    have hX3:X=3:=by omega
    have hr3:r=3:=by have hh:=Nat.le_self_pow hk0.ne' r;change r≤X at hh;have hrle:=hr.two_le;omega
    subst r
    have hk1:k=1:=by
      apply Nat.pow_right_injective (by decide :1<(3:ℕ))
      change (3:ℕ)^k=3;exact hX3
    exact ⟨rfl,by omega⟩
  · have hD:G r w∣2^i:=by rw [←h,←G_sub_one r w hr.pos];exact dvd_mul_left _ _
    have hGO:Odd (G r w):=by
      rw [Nat.odd_iff,G_mod_one (by decide :1<(2:ℕ)) (Nat.odd_iff.mp hrO)]
      exact Nat.odd_iff.mp hOdd
    have h1:=odd_div_power_two hGO hD
    obtain ⟨k,hk⟩:∃k:ℕ,w=k+1:=⟨w-1,by omega⟩
    rw [hk,Gsucc] at h1
    have hk0:0<k:=by omega
    have hPow:r≤r^k:=Nat.le_self_pow hk0.ne' _
    have hPos:=Gpos r k hk0
    have hrN:=hr.two_le
    omega

/-- Exact classification of the third-exponent-one saturation:
the only ordered odd primes r<s give the triperfect blocks
120 and 672. This is much stronger than the LTE size cap. -/
theorem linear_classification {r s u w:ℕ} (hr:r.Prime) (hs:s.Prime) (hr2:r≠2) (hrs:r<s)
    (hu:2≤u) (hw:2≤w) (h:Core (2^u) (r^w) s 1):
    r=3∧w=2∧((u=4∧s=5)∨(u=6∧s=7)):=by
  let A:=2^u
  let B:=r^w
  let D:=A+B-1
  have hA:4≤A:=by simpa [A] using Nat.pow_le_pow_right (by decide :0<(2:ℕ)) hu
  have hB:4≤B:=(Nat.pow_le_pow_left hr.two_le 2).trans (Nat.pow_le_pow_right hr.pos hw)
  have hD:0<D:=by unfold D;omega
  have hAB:D*(s+1)=A*B:=linear_core hA hB h
  have hDiv:D∣A*B:=⟨s+1,hAB.symm⟩
  let i:=v 2 D
  let j:=v r D
  have hA0:0<A:=pow_pos (by decide) _
  have hB0:0<B:=pow_pos hr.pos _
  have hC:(2:ℕ).Coprime r:=(Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
  have hiD:2^i∣D:=Nat.ordProj_dvd _ _
  have hjD:r^j∣D:=Nat.ordProj_dvd _ _
  have hiA:2^i∣A:=(hC.pow_right w |>.pow_left i).dvd_of_dvd_mul_right (hiD.trans hDiv)
  have hjB:r^j∣B:=(hC.symm.pow_right u |>.pow_left j).dvd_of_dvd_mul_left (hjD.trans hDiv)
  have hi:i≤u:=by
    have hV: v 2 A=u:=Nat.factorization_pow_self Nat.prime_two
    have hh: i≤v 2 A:=(Nat.prime_two.pow_dvd_iff_le_factorization hA0.ne').mp hiA
    omega
  have hj:j≤w:=by
    have hV:v r B=w:=Nat.factorization_pow_self hr
    have hh:j≤v r B:=(hr.pow_dvd_iff_le_factorization hB0.ne').mp hjB
    omega
  have hDeq:D=2^i*r^j:=by
    apply Nat.eq_of_factorization_eq hD.ne' (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hr.pos _)).ne'
    intro p
    change v p D=v p (2^i*r^j)
    rw [v_mul (pow_pos (by decide) _) (pow_pos hr.pos _),v_qpow Nat.prime_two,v_qpow hr]
    by_cases h2:p=2
    · subst p;simp [i,Ne.symm hr2]
    by_cases hR:p=r
    · subst p;simp [j,hr2]
    have hZero:v p D=0:=by
      by_cases hp:p.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hh
        rcases hp.dvd_mul.mp (hh.trans hDiv) with h|h
        · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
        · exact hR ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h))
      · exact Nat.factorization_eq_zero_of_not_prime _ hp
    rw [hZero,if_neg h2,if_neg hR,zero_add]
  let al:=2^i
  let be:=r^j
  let x:=2^(u-i)
  let y:=r^(w-j)
  have hAl:0<al:=pow_pos (by decide) _
  have hBe:0<be:=pow_pos hr.pos _
  have hx:0<x:=pow_pos (by decide) _
  have hy:0<y:=pow_pos hr.pos _
  have hAx:A=al*x:=by unfold A al x;rw [←pow_add,Nat.add_sub_of_le hi]
  have hBy:B=be*y:=by unfold B be y;rw [←pow_add,Nat.add_sub_of_le hj]
  have hDX:D=al*be:=hDeq
  have hMain:al*be=al*x+be*y-1:=by rw [←hDX,←hAx,←hBy]
  have hXY:x*y=s+1:=by
    have hh:al*be*(s+1)=al*be*(x*y):=by rw [←hDX,hAB,hAx,hBy,hDX];ring
    exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hAl hBe) hh).symm
  have hAY:y<al:=by
    by_contra! hn
    have hh:=Nat.mul_le_mul_left be hn
    have hhA:4≤al*x:=by rw [←hAx];exact hA
    rw [mul_comm be al,mul_comm be y] at hh
    rw [mul_comm be y] at hMain
    omega
  have hXB:x<be:=by
    by_contra! hn
    have hh:=Nat.mul_le_mul_left al hn
    have hhB:4≤be*y:=by rw [←hBy];exact hB
    omega
  have hFac:(al-y)*(be-x)=s:=by
    zify [hAY.le,hXB.le,show 1≤al*x+be*y by omega] at hMain hXY ⊢
    nlinarith
  have hDprime:al-y∣s:=by rw [←hFac];exact dvd_mul_right _ _
  rcases (Nat.dvd_prime hs).mp hDprime with h1|hS
  · have hAlY:al=y+1:=by omega
    have hBeA:be=A-1:=by
      have hEq:al*be=be*y+be:=by rw [hAlY,add_mul,mul_comm y be,one_mul]
      have hh:al*x=A:=hAx.symm
      omega
    have hJ2:2≤j:=by
      by_contra! hn
      have hS':be-x=s:=by simpa [h1] using hFac
      have hBeGt:r<be:=by omega
      have hbeLe:be≤r:=by unfold be;simpa using Nat.pow_le_pow_right hr.pos (show j≤1 by omega)
      omega
    have hE:r^j+1=2^u:=by change be+1=A;omega
    exact False.elim (no_mersenne_power (by have:=hr.two_le;omega) (hr.odd_of_ne_two hr2) hJ2 hu hE)
  · have h2:be-x=1:=by
      rw [hS] at hFac
      have hh:s*(be-x)=s*1:=by simpa using hFac
      exact Nat.eq_of_mul_eq_mul_left hs.pos hh
    have hBeX:be=x+1:=by omega
    have hAlB:al=B-1:=by
      have hEq:al*be=al*x+al:=by rw [hBeX,mul_add,mul_one]
      have hh:be*y=B:=hBy.symm
      omega
    have hE:r^w-1=2^i:=hAlB.symm
    obtain ⟨hr3,hw2⟩:=fermat_prime_power hr hr2 hw hE
    have hJpos:0<j:=by
      by_contra hn
      have hh:j=0:=by omega
      have he:be=1:=by unfold be;rw [hh,pow_zero]
      omega
    have hJcases:j=1∨j=2:=by omega
    refine ⟨hr3,hw2,?_⟩
    rcases hJcases with hj1|hj2
    · left
      have hBe3:be=3:=by unfold be;rw [hr3,hj1];decide
      have hy3:y=3:=by unfold y;rw [hr3,hw2,hj1];decide
      have hAl8:al=8:=by rw [hAlB];unfold B;rw [hr3,hw2];decide
      have hx2:x=2:=by omega
      have hA16:A=16:=by rw [hAx,hAl8,hx2]
      have hu4:u=4:=Nat.pow_right_injective (by decide :1<(2:ℕ)) hA16
      rw [hx2,hy3] at hXY
      exact ⟨hu4,by omega⟩
    · right
      have hBe9:be=9:=by unfold be;rw [hr3,hj2];decide
      have hy1:y=1:=by unfold y;rw [hr3,hw2,hj2];decide
      have hAl8:al=8:=by rw [hAlB];unfold B;rw [hr3,hw2];decide
      have hx8:x=8:=by omega
      have hA64:A=64:=by rw [hAx,hAl8,hx8]
      have hu6:u=6:=Nat.pow_right_injective (by decide :1<(2:ℕ)) hA64
      rw [hx8,hy1] at hXY
      exact ⟨hu6,by omega⟩

#print axioms linear_classification
end RankThreeLinearClassification
