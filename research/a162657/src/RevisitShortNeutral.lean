import RevisitOneDefectOptimum
namespace RevisitShortNeutral
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformOddTowerSize UniformPoweredDescendantSteering
set_option maxHeartbeats 9000000

/-- If the protected prime is currently absent from the row,
one of the first two lock-compatible increments stays quiet.
No return-period-sized reserve is necessary. -/
theorem inactive_short {p q L g:ℕ} (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (hL:0<L) (hg:0<g) (hgL:g∣L) (hQuiet:¬q∣G p L):
    ∃d:ℕ,0<d∧g∣d∧d≤2*g∧¬q∣G p (L+d):=by
  obtain ⟨r,hr,hReturn⟩:=OneCarrierWindow.exact_gate hp hq hne
  have hNot:¬r∣L:=fun h=>hQuiet ((hReturn L).mpr h)
  by_cases h:r∣L+g
  · refine ⟨2*g,by omega,dvd_mul_left _ _,le_rfl,?_⟩
    intro h'
    have hDiv:r∣L+2*g:=(hReturn _).mp h'
    have hG:r∣g:=by have hh:=Nat.dvd_sub hDiv h; rwa [show L+2*g-(L+g)=g by omega] at hh
    have hDL:=Nat.dvd_sub h hG
    exact hNot (by simpa using hDL)
  · exact ⟨g,hg,dvd_refl _,by omega,fun h'=>h ((hReturn _).mp h')⟩

/-- For an active protected odd prime, take the lcm of the lock
and just the order and power responsible for the old credit.
This base divides the old length, and either it or twice it
preserves the credit. -/
theorem active_short {p q L g:ℕ} (hp:p.Prime) (hq:q.Prime) (hq2:q≠2)
    (hne:p≠q) (hL:0<L) (hg:0<g) (hgL:g∣L) (hActive:q∣G p L):
    ∃r B d:ℕ,2≤r∧r∣L∧q∣G p r∧
      B=Nat.lcm g (r*q^(v q (L/r)))∧B∣L∧
      0<d∧g∣d∧d≤2*B∧v q (G p (L+d))=v q (G p L):=by
  obtain ⟨r,hr,hReturn⟩:=OneCarrierWindow.exact_gate hp hq hne
  have hr0:0<r:=by omega
  have hrL:r∣L:=(hReturn L).mp hActive
  have hQr:q∣G p r:=(hReturn r).mpr (dvd_refl _)
  let u:=L/r
  have hu:0<u:=Nat.div_pos (Nat.le_of_dvd hL hrL) hr0
  have hLu:r*u=L:=Nat.mul_div_cancel' hrL
  let a:=r*q^(v q u)
  have hAL:a∣L:=by
    have hd:q^(v q u)∣u:=(hq.pow_dvd_iff_le_factorization hu.ne').mpr le_rfl
    rw [←hLu]
    exact Nat.mul_dvd_mul_left r hd
  let B:=Nat.lcm g a
  have hgB:g∣B:=Nat.dvd_lcm_left _ _
  have haB:a∣B:=Nat.dvd_lcm_right _ _
  have hBL:B∣L:=Nat.lcm_dvd hgL hAL
  have hB:0<B:=by exact Nat.pos_of_dvd_of_pos hBL hL
  have hrB:r∣B:=(dvd_mul_right _ _).trans haB
  let b:=B/r
  let k:=L/B
  have hb:0<b:=Nat.div_pos (Nat.le_of_dvd hB hrB) hr0
  have hk:0<k:=Nat.div_pos (Nat.le_of_dvd hL hBL) hB
  have hBb:r*b=B:=Nat.mul_div_cancel' hrB
  have hLk:B*k=L:=Nat.mul_div_cancel' hBL
  have hub:u=b*k:=by
    apply Nat.eq_of_mul_eq_mul_left hr0
    rw [hLu,←mul_assoc,hBb,hLk]
  have hPow:q^(v q u)∣b:=by
    obtain ⟨w,hw⟩:=haB
    refine ⟨w,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hr0
    rw [hBb,hw]
    unfold a;ring
  have hLe:v q u≤v q b:=(hq.pow_dvd_iff_le_factorization hb.ne').mp hPow
  have hVal:v q u=v q b+v q k:=by rw [hub,v_mul hb hk]
  have hK0:v q k=0:=by omega
  have hKno:¬q∣k:=by
    intro h
    have hh:=hq.factorization_pos_of_dvd hk.ne' h
    change 0<v q k at hh
    omega
  have hChoice:∃j:ℕ,0<j∧j≤2∧¬q∣k+j:=by
    by_cases h:q∣k+1
    · refine ⟨2,by decide,le_rfl,?_⟩
      intro h'
      have hOne:q∣1:=by have hd:=Nat.dvd_sub h' h; simpa using hd
      exact hq.not_dvd_one hOne
    · exact ⟨1,by decide,by decide,h⟩
  obtain ⟨j,hj,hj2,hJ⟩:=hChoice
  let d:=B*j
  have hd:0<d:=Nat.mul_pos hB hj
  have hdG:g∣d:=hgB.trans (dvd_mul_right _ _)
  have hNew:L+d=B*(k+j):=by unfold d;rw [mul_add,hLk]
  have hRnew:r∣L+d:=by rw [hNew];exact hrB.trans (dvd_mul_right _ _)
  have hNewDiv:(L+d)/r=b*(k+j):=by
    have hEq:r*(b*(k+j))=L+d:=by rw [←mul_assoc,hBb,←hNew]
    rw [←hEq,Nat.mul_div_cancel_left _ hr0]
  have hOld:=carry_active hq hq2 hp.one_lt hr0 hL hQr hrL
  have hNewV:=carry_active hq hq2 hp.one_lt hr0 (by omega:0<L+d) hQr hRnew
  have hJ0:v q (k+j)=0:=Nat.factorization_eq_zero_of_not_dvd hJ
  have he:v q ((L+d)/r)=v q (L/r):=by
    rw [hNewDiv,v_mul hb (by omega),hJ0,add_zero]
    change v q b=v q u
    omega
  refine ⟨r,B,d,hr,hrL,hQr,rfl,hBL,hd,hdG,by unfold d;simpa [mul_comm] using Nat.mul_le_mul_left B hj2,?_⟩
  omega

/-- In all phases there is a lock-compatible neutral increment
at most twice the existing row length, and at most twice the
lock in the quiet phase. -/
theorem short_neutral {p q L g:ℕ} (hp:p.Prime) (hq:q.Prime) (hq2:q≠2)
    (hne:p≠q) (hL:0<L) (hg:0<g) (hgL:g∣L):
    ∃d:ℕ,0<d∧g∣d∧d≤2*L∧v q (G p (L+d))=v q (G p L):=by
  by_cases h:q∣G p L
  · obtain ⟨r,B,d,hr,hrL,hQr,hB,hBL,hd,hD,hBound,hV⟩:=active_short hp hq hq2 hne hL hg hgL h
    exact ⟨d,hd,hD,hBound.trans (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hL hBL)),hV⟩
  · obtain ⟨d,hd,hD,hBound,hNo⟩:=inactive_short hp hq hne hL hg hgL h
    exact ⟨d,hd,hD,hBound.trans (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hL hgL)),by
      unfold v;rw [Nat.factorization_eq_zero_of_not_dvd hNo,Nat.factorization_eq_zero_of_not_dvd h]⟩

#print axioms inactive_short
#print axioms active_short
#print axioms short_neutral
end RevisitShortNeutral
