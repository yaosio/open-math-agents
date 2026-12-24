import RevisitCatalyticEscape
namespace RevisitCoupledPredecessor
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 10000000

/-- Reversible coupled predecessor rewrite. If y=σ(x²) is
prime, dropping y and reducing x²→x has net stock multiplier
D/(D+1), D=x(x+1)/2. A temporary fresh odd prime r whose stock
is not consumed by D+1 supplies the missing even factor.
All four moves are canonical and restore the catalyst. -/
theorem coupled_remove {n x y r R D c k:ℕ}
    (hx:x.Prime) (hy:y.Prime) (hr:r.Prime)
    (hxy:x≠y) (hxr:x≠r) (hyr:y≠r)
    (hR:0<R) (hxR:x.Coprime R) (hyR:y.Coprime R) (hrR:r.Coprime R)
    (hY:y=G x 3) (hD:2*D=x*(x+1)) (hc:r+1=2*c)
    (h:Reach n (x^2*y*R) ((D+1)*r*k)):
    Reach n (x*R) (D*r*k):=by
  have hG1 (p:ℕ):G p 1=1:=by simp [G]
  have hG2 (p:ℕ):G p 2=p+1:=by simp [G,Finset.sum_range_succ,add_comm]
  have hG3:G x 3=x^2+x+1:=by simp [G,Finset.sum_range_succ];ring
  have hY2:y+1=2*(D+1):=by rw [←hY] at hG3;rw [mul_add,mul_one,hD,hG3];ring
  have hxyC:x.Coprime y:=(Nat.coprime_primes hx hy).mpr hxy
  have hxrC:x.Coprime r:=(Nat.coprime_primes hx hr).mpr hxr
  have hyrC:y.Coprime r:=(Nat.coprime_primes hy hr).mpr hyr
  let M:=x^2*y*R
  let Z:=(D+1)*r*k
  let V:=(D+1)*k*(r+1)
  have hM:0<M:=Nat.mul_pos (Nat.mul_pos (pow_pos hx.pos _) hy.pos) hR
  have hrC:r.Coprime M:=((hxrC.symm.pow_right _).mul_right hyrC.symm).mul_right hrR
  have hPay:r∣Z:=⟨(D+1)*k,by unfold Z;ring⟩
  have hRow:Z*G r (0+1+1)=V*r^1*G r (0+1):=by
    rw [show (0+1+1:ℕ)=2 by decide,show (0+1:ℕ)=1 by decide,hG1,hG2,pow_one,mul_one]
    unfold V Z;ring
  have h1:Reach n (M*r) V:=Reach.up (show Reach n M Z from h)
    ⟨r,0,1,M,hr,by decide,hM,hrC,by simp,by simp,by simp,by simpa using hPay,hRow⟩
  let R1:=x^2*R*r
  let W:=y*k*c
  have hR1:0<R1:=Nat.mul_pos (Nat.mul_pos (pow_pos hx.pos _) hR) hr.pos
  have hyC:y.Coprime R1:=((hxyC.symm.pow_right _).mul_right hyR).mul_right hyrC
  have hYform:M*r=R1*y:=by unfold M R1;ring
  have hYpay:y∣W:=dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hYrow:W*G y (0+1+1)=V*y^1*G y (0+1):=by
    rw [show (0+1+1:ℕ)=2 by decide,show (0+1:ℕ)=1 by decide,hG1,hG2,pow_one,mul_one,hY2]
    unfold W V;rw [hc];ring
  have h2:Reach n R1 W:=Reach.down h1
    ⟨y,0,1,R1,hy,by decide,hR1,hyC,by simp,(by simpa using hYform),by simp,by simpa using hYpay,hYrow⟩
  let R2:=R*r
  let M2:=x*R2
  let U:=D*k*(r+1)
  have hR2:0<R2:=Nat.mul_pos hR hr.pos
  have hxC:x.Coprime R2:=hxR.mul_right hxrC
  have hM2:0<M2:=Nat.mul_pos hx.pos hR2
  have hXform:R1=M2*x:=by unfold R1 M2 R2;ring
  have hXpay:x∣U:=by
    have hU:U=x*(x+1)*k*c:=by unfold U;rw [hc,←hD];ring
    rw [hU]
    exact ⟨(x+1)*k*c,by ring⟩
  have hXrow:U*G x (1+1+1)=W*x^1*G x (1+1):=by
    rw [show (1+1+1:ℕ)=3 by decide,show (1+1:ℕ)=2 by decide,hG2,←hY,pow_one]
    unfold U W
    rw [hc]
    calc
      _=(2*D)*k*c*y:=by ring
      _=x*(x+1)*k*c*y:=by rw [hD]
      _=_:=by ring
  have h3:Reach n M2 U:=Reach.down h2
    ⟨x,1,1,R2,hx,by decide,hR2,hxC,by unfold M2;simp,(by simpa using hXform),by simp,by simpa using hXpay,hXrow⟩
  have hrC':r.Coprime (x*R):=hxrC.symm.mul_right hrR
  have hrForm:M2=(x*R)*r:=by unfold M2 R2;ring
  have hrD:r∣D*r*k:=dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hrRow:(D*r*k)*G r (0+1+1)=U*r^1*G r (0+1):=by
    rw [show (0+1+1:ℕ)=2 by decide,show (0+1:ℕ)=1 by decide,hG1,hG2,pow_one,mul_one]
    unfold U;ring
  exact Reach.down h3 ⟨r,0,1,x*R,hr,by decide,Nat.mul_pos hx.pos hR,hrC',by simp,(by simpa using hrForm),by simp,by simpa using hrD,hrRow⟩

/-- Reversible coupled predecessor rewrite. If y=G_x(L) is
prime, dropping y and reducing the x-exponent by one has net stock multiplier
D/(D+1), D=(y−1)/2. A temporary fresh odd prime r whose stock
is not consumed by D+1 supplies the missing even factor.
All four moves are canonical and restore the catalyst. -/
theorem coupled_remove_general {n x y r R D c k L:ℕ}
    (hx:x.Prime) (hy:y.Prime) (hr:r.Prime)
    (hxy:x≠y) (hxr:x≠r) (hyr:y≠r)
    (hR:0<R) (hxR:x.Coprime R) (hyR:y.Coprime R) (hrR:r.Coprime R)
    (hL:2≤L) (hY:y=G x L) (hD:2*D=x*G x (L-1)) (hc:r+1=2*c)
    (h:Reach n (x^(L-1)*y*R) ((D+1)*r*k)):
    Reach n (x^(L-2)*R) (D*r*k):=by
  have hG1 (p:ℕ):G p 1=1:=by simp [G]
  have hG2 (p:ℕ):G p 2=p+1:=by simp [G,Finset.sum_range_succ,add_comm]
  have hG3:G x L=1+x*G x (L-1):=by
    calc
      _=G x (1+(L-1)):=by congr 1;omega
      _=_:=by rw [Gadd,hG1,pow_one]
  have hY2:y+1=2*(D+1):=by rw [←hY] at hG3;rw [mul_add,mul_one,hD,hG3];ring
  have hxyC:x.Coprime y:=(Nat.coprime_primes hx hy).mpr hxy
  have hxrC:x.Coprime r:=(Nat.coprime_primes hx hr).mpr hxr
  have hyrC:y.Coprime r:=(Nat.coprime_primes hy hr).mpr hyr
  let M:=x^(L-1)*y*R
  let Z:=(D+1)*r*k
  let V:=(D+1)*k*(r+1)
  have hM:0<M:=Nat.mul_pos (Nat.mul_pos (pow_pos hx.pos _) hy.pos) hR
  have hrC:r.Coprime M:=((hxrC.symm.pow_right _).mul_right hyrC.symm).mul_right hrR
  have hPay:r∣Z:=⟨(D+1)*k,by unfold Z;ring⟩
  have hRow:Z*G r (0+1+1)=V*r^1*G r (0+1):=by
    rw [show (0+1+1:ℕ)=2 by decide,show (0+1:ℕ)=1 by decide,hG1,hG2,pow_one,mul_one]
    unfold V Z;ring
  have h1:Reach n (M*r) V:=Reach.up (show Reach n M Z from h)
    ⟨r,0,1,M,hr,by decide,hM,hrC,by simp,by simp,by simp,by simpa using hPay,hRow⟩
  let R1:=x^(L-1)*R*r
  let W:=y*k*c
  have hR1:0<R1:=Nat.mul_pos (Nat.mul_pos (pow_pos hx.pos _) hR) hr.pos
  have hyC:y.Coprime R1:=((hxyC.symm.pow_right _).mul_right hyR).mul_right hyrC
  have hYform:M*r=R1*y:=by unfold M R1;ring
  have hYpay:y∣W:=dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hYrow:W*G y (0+1+1)=V*y^1*G y (0+1):=by
    rw [show (0+1+1:ℕ)=2 by decide,show (0+1:ℕ)=1 by decide,hG1,hG2,pow_one,mul_one,hY2]
    unfold W V;rw [hc];ring
  have h2:Reach n R1 W:=Reach.down h1
    ⟨y,0,1,R1,hy,by decide,hR1,hyC,by simp,(by simpa using hYform),by simp,by simpa using hYpay,hYrow⟩
  let R2:=R*r
  let M2:=x^(L-2)*R2
  let U:=D*k*(r+1)
  have hR2:0<R2:=Nat.mul_pos hR hr.pos
  have hxC:x.Coprime R2:=hxR.mul_right hxrC
  have hM2:0<M2:=Nat.mul_pos (pow_pos hx.pos _) hR2
  have hXform:R1=M2*x:=by
    unfold R1 M2 R2
    have hh:x^(L-1)=x^(L-2)*x:=by rw [←pow_succ,show L-2+1=L-1 by omega]
    rw [hh];ring
  have hXpay:x∣U:=by
    have hU:U=x*G x (L-1)*k*c:=by unfold U;rw [hc,←hD];ring
    rw [hU]
    exact ⟨G x (L-1)*k*c,by ring⟩
  have hXrow:U*G x ((L-2)+1+1)=W*x^1*G x ((L-2)+1):=by
    rw [show L-2+1+1=L by omega,show L-2+1=L-1 by omega,←hY,pow_one]
    unfold U W
    rw [hc]
    calc
      _=(2*D)*k*c*y:=by ring
      _=x*G x (L-1)*k*c*y:=by rw [hD]
      _=_:=by ring
  have h3:Reach n M2 U:=Reach.down h2
    ⟨x,L-2,1,R2,hx,by decide,hR2,hxC,by rfl,(by simpa using hXform),by simp,by simpa using hXpay,hXrow⟩
  have hrC':r.Coprime (x^(L-2)*R):=(hxrC.symm.pow_right _).mul_right hrR
  have hrForm:M2=(x^(L-2)*R)*r:=by unfold M2 R2;ring
  have hrD:r∣D*r*k:=dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hrRow:(D*r*k)*G r (0+1+1)=U*r^1*G r (0+1):=by
    rw [show (0+1+1:ℕ)=2 by decide,show (0+1:ℕ)=1 by decide,hG1,hG2,pow_one,mul_one]
    unfold U;ring
  exact Reach.down h3 ⟨r,0,1,x^(L-2)*R,hr,by decide,Nat.mul_pos (pow_pos hx.pos _) hR,hrC',by simp,(by simpa using hrForm),by simp,by simpa using hrD,hrRow⟩


#print axioms coupled_remove
#print axioms coupled_remove_general
end RevisitCoupledPredecessor
