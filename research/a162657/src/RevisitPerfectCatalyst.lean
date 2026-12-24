import RevisitFreshSize
import RevisitReversibleInduction
namespace RevisitPerfectCatalyst
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 12000000

/-- Buy any fresh prime with one unit available; the row is
length one and its successor is produced exactly. -/
theorem fresh_edge {M Z p:ℕ} (hp:p.Prime) (hM:0<M) (hC:p.Coprime M) (hPay:p∣Z):
    Edge M Z (M*p) ((Z/p)*(p+1)):=by
  have hG1:G p 1=1:=by simp [G]
  have hG2:G p 2=p+1:=by simp [G,Finset.sum_range_succ,add_comm]
  have hEq:Z*G p (0+1+1)=((Z/p)*(p+1))*p^1*G p (0+1):=by
    rw [show (0+1+1:ℕ)=2 by decide,show (0+1:ℕ)=1 by decide,hG1,hG2,pow_one,mul_one]
    calc
      _=(Z/p*p)*(p+1):=by rw [Nat.div_mul_cancel hPay]
      _=_:=by ring
  exact ⟨p,0,1,M,hp,by decide,hM,hC,by simp,by simp,by simp,by simpa using hPay,hEq⟩

/-- A fresh odd prime r≠3 is a temporary catalyst for inserting
the perfect block 6. Four canonical moves buy r,2,3 and undo
r, doubling residual without changing any odd target deficit.
No simultaneous free-block insertion assumption is needed. -/
theorem insert_six {n M Z r:ℕ} (hn:0<n) (h:Reach n M Z)
    (hr:r.Prime) (hr2:r≠2) (hr3:r≠3) (hrC:r.Coprime M)
    (h2C:(2:ℕ).Coprime M) (h3C:(3:ℕ).Coprime M) (hPay:r∣Z):
    Reach n (M*6) (2*Z):=by
  have hM:0<M:=(invariant hn h).1
  have hZ:0<Z:=(invariant hn h).2.1
  let U:=Z/r
  have hU:0<U:=Nat.div_pos (Nat.le_of_dvd hZ hPay) hr.pos
  have hUZ:U*r=Z:=Nat.div_mul_cancel hPay
  let V:=U*(r+1)
  have h1:Reach n (M*r) V:=Reach.up h (fresh_edge hr hM hrC hPay)
  have hEven:2∣r+1:=by
    have hh:=Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
    omega
  have hV:2∣V:=dvd_mul_of_dvd_right hEven U
  have hC2:(2:ℕ).Coprime (M*r):=h2C.mul_right ((Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm)
  have hE2:=fresh_edge Nat.prime_two (Nat.mul_pos hM hr.pos) hC2 hV
  let W:=(V/2)*3
  have h2:Reach n (M*r*2) W:=Reach.up h1 hE2
  have hC3:(3:ℕ).Coprime (M*r*2):=
    (h3C.mul_right ((Nat.coprime_primes (by decide:(3:ℕ).Prime) hr).mpr hr3.symm)).mul_right (by decide)
  have hWD:3∣W:=dvd_mul_left _ _
  have hE3:=fresh_edge (by decide:(3:ℕ).Prime) (Nat.mul_pos (Nat.mul_pos hM hr.pos) (by decide:0<(2:ℕ))) hC3 hWD
  have h3:Reach n (M*r*2*3) ((W/3)*4):=Reach.up h2 hE3
  have hW:W/3=V/2:=by unfold W;rw [Nat.mul_div_cancel _ (by decide:0<(3:ℕ))]
  have h2V:V/2*2=V:=Nat.div_mul_cancel hV
  have hDouble:(W/3)*4=2*V:=by
    rw [hW,show (4:ℕ)=2*2 by decide,←mul_assoc,h2V];ring
  rw [hDouble,show M*r*2*3=M*6*r by ring] at h3
  have hRC:r.Coprime (M*6):=hrC.mul_right (by
    have h1: r.Coprime 2:=(Nat.coprime_primes hr Nat.prime_two).mpr hr2
    have h2: r.Coprime 3:=(Nat.coprime_primes hr (by decide:(3:ℕ).Prime)).mpr hr3
    simpa using h1.mul_right h2)
  have hPaid:r∣2*Z:=hPay.trans (dvd_mul_left _ _)
  have hR:=fresh_edge hr (Nat.mul_pos hM (by decide:0<(6:ℕ))) hRC hPaid
  have hQuot:(2*Z)/r=2*U:=by
    rw [←hUZ,←mul_assoc,Nat.mul_div_cancel _ hr.pos]
  have hV':((2*Z)/r)*(r+1)=2*V:=by rw [hQuot];unfold V;ring
  rw [hV'] at hR
  exact Reach.down h3 hR

/-- Every n>1 can reach the same perfect seed 6 with stock 2n.
For a prime factor 2 or 3 use the two elementary moves;
otherwise use the reversible catalyst. -/
theorem perfect_seed {n:ℕ} (hn:1<n):Reach n 6 (2*n):=by
  have hN:0<n:=by omega
  have h0:Reach n 1 n:=Reach.start
  obtain ⟨r,hr,hD⟩:=Nat.exists_prime_and_dvd (by omega:n≠1)
  by_cases h2:r=2
  · subst r
    have h1:Reach n 2 ((n/2)*3):=by simpa using Reach.up h0 (fresh_edge Nat.prime_two (by decide:0<(1:ℕ)) (by decide) hD)
    have hE:=fresh_edge (by decide:(3:ℕ).Prime) (by decide:0<(2:ℕ)) (by decide) (dvd_mul_left 3 (n/2))
    have h2N:n/2*2=n:=Nat.div_mul_cancel hD
    have hV:((n/2)*3)/3*4=2*n:=by
      rw [Nat.mul_div_cancel _ (by decide:0<(3:ℕ))]
      calc
        _=2*(n/2*2):=by ring
        _=2*n:=by rw [h2N]
    rw [hV] at hE
    exact Reach.up h1 hE
  · by_cases h3:r=3
    · subst r
      have h1:Reach n 3 ((n/3)*4):=by simpa using Reach.up h0 (fresh_edge (by decide:(3:ℕ).Prime) (by decide:0<(1:ℕ)) (by decide) hD)
      have hPay:(2:ℕ)∣(n/3)*4:=dvd_mul_of_dvd_right (by decide:2∣(4:ℕ)) _
      have hE:=fresh_edge Nat.prime_two (by decide:0<(3:ℕ)) (by decide) hPay
      have h3N:n/3*3=n:=Nat.div_mul_cancel hD
      have hV:((n/3)*4)/2*3=2*n:=by
        rw [show (4:ℕ)=2*2 by decide,←mul_assoc,Nat.mul_div_cancel _ (by decide:0<(2:ℕ))]
        calc
          _=2*(n/3*3):=by ring
          _=2*n:=by rw [h3N]
      rw [hV] at hE
      exact Reach.up h1 hE
    · simpa using insert_six hN h0 hr h2 h3 (by simp) (by decide) (by decide) hD

#print axioms insert_six
#print axioms perfect_seed
end RevisitPerfectCatalyst
