import RankCoprimeWindow
import DyadicCarryCore
import RevisitLockRemainder
namespace RevisitRankNeutral
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformOddTowerSize UniformPoweredDescendantSteering
set_option maxHeartbeats 12000000

theorem exact_return {p r:ℕ} (hp:p.Prime) (hr:r.Prime) (hne:p≠r):
    ∃d:ℕ,2≤d∧(∀L:ℕ,r∣G p L↔d∣L)∧
      (∀L:ℕ,0<L→d∣L→v r (G p L)=v r (G p d)+v r (L/d)):=by
  by_cases hr2:r=2
  · subst r
    have hOdd:=hp.odd_of_ne_two hne
    exact ⟨2,le_rfl,DyadicCarryCore.gate hOdd,fun L hL hD=>DyadicCarryCore.active hOdd hL hD⟩
  · obtain ⟨d,hd,hGate⟩:=OneCarrierWindow.exact_gate hp hr hne
    refine ⟨d,hd,hGate,?_⟩
    intro L hL hD
    exact carry_active hr hr2 hp.one_lt (by omega) hL ((hGate d).mpr (dvd_refl _)) hD

/-- A base containing the exact valuation-relevant portion of
the old active length permits any coprime multiplier, not only
a full high-power period. Works also for protected prime 2. -/
theorem active_multiplier {p r d L B j:ℕ} (hr:r.Prime) (hd:0<d) (hL:0<L)
    (hB:0<B) (hBL:B∣L) (hA:d*r^(v r (L/d))∣B)
    (hCarry:∀K:ℕ,0<K→d∣K→v r (G p K)=v r (G p d)+v r (K/d))
    (hAvoid:¬r∣L/B+j):
    v r (G p (L+B*j))=v r (G p L):=by
  have hdB:d∣B:=(dvd_mul_right _ _).trans hA
  have hdL:d∣L:=hdB.trans hBL
  let u:=L/d
  have hu:0<u:=Nat.div_pos (Nat.le_of_dvd hL hdL) hd
  have hLu:d*u=L:=Nat.mul_div_cancel' hdL
  let b:=B/d
  let k:=L/B
  have hb:0<b:=Nat.div_pos (Nat.le_of_dvd hB hdB) hd
  have hk:0<k:=Nat.div_pos (Nat.le_of_dvd hL hBL) hB
  have hBb:d*b=B:=Nat.mul_div_cancel' hdB
  have hLk:B*k=L:=Nat.mul_div_cancel' hBL
  have hub:u=b*k:=by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [hLu,←mul_assoc,hBb,hLk]
  have hPow:r^(v r u)∣b:=by
    obtain ⟨w,hw⟩:=hA
    refine ⟨w,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [hBb,hw];ring
  have hLe:v r u≤v r b:=(hr.pow_dvd_iff_le_factorization hb.ne').mp hPow
  have hVal:v r u=v r b+v r k:=by rw [hub,v_mul hb hk]
  have hNew:L+B*j=B*(k+j):=by rw [mul_add,hLk]
  have hdNew:d∣L+B*j:=by rw [hNew];exact hdB.trans (dvd_mul_right _ _)
  have hNewDiv:(L+B*j)/d=b*(k+j):=by
    have hEq:d*(b*(k+j))=L+B*j:=by rw [←mul_assoc,hBb,←hNew]
    rw [←hEq,Nat.mul_div_cancel_left _ hd]
  have hJ0:v r (k+j)=0:=Nat.factorization_eq_zero_of_not_dvd hAvoid
  have he:v r ((L+B*j)/d)=v r (L/d):=by
    rw [hNewDiv,v_mul hb (by omega),hJ0,add_zero]
    change v r b=v r u
    omega
  rw [hCarry _ (by omega) hdNew,hCarry _ hL hdL,he]

/-- Arbitrary finite protected support: some neutral increment
is a lock-compatible multiple of a base B dividing L, with
a multiplier bounded solely by the number of protected primes.
Compare the former Euler period which grew exponentially in
the actual prime sizes and row valuations. -/
theorem rank_neutral {p L g:ℕ} (hp:p.Prime) (hL:0<L) (hg:0<g) (hgL:g∣L)
    (S:Finset ℕ) (hS:∀r∈S,r.Prime∧r≠p):
    ∃B δ:ℕ,0<B∧g∣B∧B∣L∧0<δ∧B∣δ∧
      δ≤B*((S.card+1)*(S.card+1).factorial+1)∧
      (∀r∈S,v r (G p (L+δ))=v r (G p L)):=by
  classical
  have hEach:∀r:ℕ,∃d:ℕ,r∈S→2≤d∧(∀K:ℕ,r∣G p K↔d∣K)∧
    (∀K:ℕ,0<K→d∣K→v r (G p K)=v r (G p d)+v r (K/d)):=by
    intro r
    by_cases hr:r∈S
    · obtain ⟨d,hd,hGate,hCarry⟩:=exact_return hp (hS r hr).1 (hS r hr).2.symm
      exact ⟨d,fun _=>⟨hd,hGate,hCarry⟩⟩
    · exact ⟨1,fun h=>False.elim (hr h)⟩
  choose d hD using hEach
  let A (r:ℕ):ℕ:=if d r∣L then d r*r^(v r (L/d r)) else 1
  have hAL:∀r∈S,A r∣L:=by
    intro r hr
    have hd:0<d r:=by have hh:=(hD r hr).1;omega
    unfold A
    split
    · rename_i h
      have hu:0<L/d r:=Nat.div_pos (Nat.le_of_dvd hL h) hd
      have hPow:r^(v r (L/d r))∣L/d r:=((hS r hr).1.pow_dvd_iff_le_factorization hu.ne').mpr le_rfl
      have hEq:d r*(L/d r)=L:=Nat.mul_div_cancel' h
      have hh:=Nat.mul_dvd_mul_left (d r) hPow
      rw [hEq] at hh
      exact hh
    · exact one_dvd _
  let B:=Nat.lcm g (S.lcm A)
  have hgB:g∣B:=Nat.dvd_lcm_left _ _
  have hAB:∀r∈S,A r∣B:=fun r hr=>(Finset.dvd_lcm hr).trans (Nat.dvd_lcm_right _ _)
  have hBL:B∣L:=Nat.lcm_dvd hgL (Finset.lcm_dvd hAL)
  have hB:0<B:=Nat.pos_of_dvd_of_pos hBL hL
  let k:=L/B
  have hk:0<k:=Nat.div_pos (Nat.le_of_dvd hL hBL) hB
  have hLk:B*k=L:=Nat.mul_div_cancel' hBL
  have hChoice:∀r:ℕ,∃ell:ℕ,r∈S→ell.Prime∧
      (d r∣L→ell=r)∧(¬d r∣L→ell∣d r/Nat.gcd (d r) B):=by
    intro r
    by_cases hr:r∈S
    · by_cases h:d r∣L
      · exact ⟨r,fun _=>⟨(hS r hr).1,fun _=>rfl,fun hn=>False.elim (hn h)⟩⟩
      · let R:=d r/Nat.gcd (d r) B
        have hd:0<d r:=by have hh:=(hD r hr).1;omega
        have hR:R≠1:=by
          intro he
          apply h
          have hDiv:R∣k:=by rw [he];exact one_dvd _
          have hDB:d r∣B*k:=(RevisitLockRemainder.reduce_lock hd).mpr hDiv
          rwa [hLk] at hDB
        obtain ⟨ell,hEll,hDiv⟩:=Nat.exists_prime_and_dvd hR
        exact ⟨ell,fun _=>⟨hEll,fun hh=>False.elim (h hh),fun _=>hDiv⟩⟩
    · exact ⟨1,fun h=>False.elim (hr h)⟩
  choose ell hEll using hChoice
  let P:=S.image ell
  have hP:∀t∈P,t.Prime:=by
    intro t ht
    obtain ⟨r,hr,rfl⟩:=mem_image.mp ht
    exact (hEll r hr).1
  have hCard:P.card≤S.card:=card_image_le
  obtain ⟨j,hj,hjB,hAvoid⟩:=RankCoprimeWindow.exists_offset P hP hCard k
  let δ:=B*j
  refine ⟨B,δ,hB,hgB,hBL,Nat.mul_pos hB hj,dvd_mul_right _ _,Nat.mul_le_mul_left B hjB,?_⟩
  intro r hr
  have hPrime:=(hS r hr).1
  have hd:0<d r:=by have hh:=(hD r hr).1;omega
  have hAvoidEll:¬ell r∣k+j:=hAvoid (ell r) (mem_image.mpr ⟨r,hr,rfl⟩)
  by_cases h:d r∣L
  · have hA:d r*r^(v r (L/d r))∣B:=by
      have hh:=hAB r hr
      simpa [A,h] using hh
    have hEq:ell r=r:=(hEll r hr).2.1 h
    rw [hEq] at hAvoidEll
    exact active_multiplier hPrime hd hL hB hBL hA (hD r hr).2.2 hAvoidEll
  · have hOld:¬r∣G p L:=fun hh=>h (((hD r hr).2.1 L).mp hh)
    have hNew:¬r∣G p (L+δ):=by
      intro hh
      have hReturn:d r∣L+δ:=((hD r hr).2.1 (L+δ)).mp hh
      have hE:L+δ=B*(k+j):=by unfold δ;rw [mul_add,hLk]
      rw [hE] at hReturn
      have hDiv:d r/Nat.gcd (d r) B∣k+j:=(RevisitLockRemainder.reduce_lock hd).mp hReturn
      exact hAvoidEll (((hEll r hr).2.2 h).trans hDiv)
    exact (Nat.factorization_eq_zero_of_not_dvd hNew).trans (Nat.factorization_eq_zero_of_not_dvd hOld).symm

#print axioms exact_return
#print axioms active_multiplier
#print axioms rank_neutral
end RevisitRankNeutral
