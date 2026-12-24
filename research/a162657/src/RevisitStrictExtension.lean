import RevisitReversibleWalk
namespace RevisitStrictExtension
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 9000000

theorem witness96:Reach 96 56064 259:=by
  have h0:Reach 96 1 96:=Reach.start
  have h1:Reach 96 2 144:=Reach.up h0 ⟨2,0,1,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h2:Reach 96 4 168:=Reach.up h1 ⟨2,1,1,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h3:Reach 96 28 192:=Reach.up h2 ⟨7,0,1,4,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h4:Reach 96 224 216:=Reach.up h3 ⟨2,2,3,7,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h5:Reach 96 1792 219:=Reach.up h4 ⟨2,5,3,7,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h6:Reach 96 130816 222:=Reach.up h5 ⟨73,0,1,1792,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h7:Reach 96 392448 296:=Reach.up h6 ⟨3,0,1,130816,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact Reach.down h7 ⟨7,0,1,56064,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem exact96:Den 56064=96:=sound (by decide) witness96 (by decide)

theorem v2target:v 2 56064=8:=by
  rw [show (56064:ℕ)=2^8*219 by decide,v_mul (by decide:0<(2:ℕ)^8) (by decide:0<(219:ℕ)),v_qpow Nat.prime_two,show v 2 219=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
  simp
theorem v3target:v 3 56064=1:=by
  rw [show (56064:ℕ)=3^1*18688 by decide,v_mul (by decide:0<(3:ℕ)^1) (by decide:0<(18688:ℕ)),v_qpow (by decide:(3:ℕ).Prime),show v 3 18688=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
  simp
theorem v73target:v 73 56064=1:=by
  rw [show (56064:ℕ)=73^1*768 by decide,v_mul (by decide:0<(73:ℕ)^1) (by decide:0<(768:ℕ)),v_qpow (by decide:(73:ℕ).Prime),show v 73 768=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
  simp

/-- This particular exact witness has no incoming canonical edge
at all, hence no monotone path. A temporary 7-row makes it
reversibly reachable. Thus reversals strictly enlarge the class
of reachable witnesses (not necessarily reachable denominators). -/
theorem no_incoming (m Z:ℕ):¬Edge m Z 56064 259:=by
  rintro ⟨p,e,d,R,hp,hd,hR,hC,hm,hM,hDiv,hPay,hEq⟩
  have hMform:56064=p^(e+d)*R:=by rw [hM,hm,pow_add];ring
  have hDP:p∣56064:=by rw [hMform];exact (dvd_pow_self p (by omega)).trans (dvd_mul_right _ _)
  have hVR:v p R=0:=factorization_coprime_zero hp hC
  have hV:v p 56064=e+d:=by
    rw [hMform,v_mul (pow_pos hp.pos _) hR,v_qpow hp,hVR]
    simp
  have hStock:G p (e+d+1)∣259*G p (e+1):=by
    have hh:G p (e+d+1)∣p^d*(259*G p (e+1)):=⟨Z,by calc
      _=259*p^d*G p (e+1):=by ring
      _=Z*G p (e+d+1):=hEq.symm
      _=G p (e+d+1)*Z:=by ring⟩
    exact (RankThreeSaturationHigh.geom_coprime_pow hp (by omega:0<e+d+1)).dvd_of_dvd_mul_left hh
  rw [show (56064:ℕ)=2^8*(3*73) by decide] at hDP
  rcases hp.dvd_mul.mp hDP with h2|hOther
  · have he:p=2:=(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    subst p
    rw [v2target] at hV
    have hE:e<8:=by omega
    rw [show e+d+1=9 by omega] at hStock
    interval_cases e <;> exact (by decide : ¬G 2 9 ∣ 259*G 2 _) hStock
  · rcases hp.dvd_mul.mp hOther with h3|h73
    · have he:p=3:=(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3
      subst p
      rw [v3target] at hV
      have hE:e=0:=by omega
      have hdE:d=1:=by omega
      subst e;subst d
      exact (by decide:¬G 3 2∣259*G 3 1) hStock
    · have he:p=73:=(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h73
      subst p
      rw [v73target] at hV
      have hE:e=0:=by omega
      have hdE:d=1:=by omega
      subst e;subst d
      exact (by decide:¬G 73 2∣259*G 73 1) hStock

theorem final_edge {n M W k:ℕ} (h:RevisitCanonicalWalk.Walk true n M W k)
    (hM:M≠1):∃m Z:ℕ,Edge m Z M W:=by
  cases h with
  | start=>exact False.elim (hM rfl)
  | step hPrev hp hd hR hC hm hPay hEq hDiv=>
    exact ⟨_,_,_,_,_,_,hp,hd,hR,hC,hm,rfl,hDiv rfl,hPay,hEq⟩

theorem no_monotone96 (k:ℕ):¬RevisitCanonicalWalk.Walk true 96 56064 259 k:=by
  intro h
  obtain ⟨m,Z,hE⟩:=final_edge h (by decide)
  exact no_incoming m Z hE

#print axioms witness96
#print axioms exact96
#print axioms no_incoming
#print axioms no_monotone96
end RevisitStrictExtension
