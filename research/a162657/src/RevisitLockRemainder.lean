import RevisitLockedGate
namespace RevisitLockRemainder
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 9000000

/-- A lock is exactly the unpaid portion of the old geometric row.
The reduced quotient is all that matters; stock outside it has
no role in the locked period. -/
theorem reduce_lock {A Z B:ℕ} (hA:0<A):
    A∣Z*B ↔ A/(Nat.gcd A Z)∣B:=by
  let c:=Nat.gcd A Z
  have hc:0<c:=Nat.gcd_pos_of_pos_left _ hA
  have hAc:A/c*c=A:=Nat.div_mul_cancel (Nat.gcd_dvd_left A Z)
  have hZc:Z/c*c=Z:=Nat.div_mul_cancel (Nat.gcd_dvd_right A Z)
  have hC:(A/c).Coprime (Z/c):=Nat.coprime_div_gcd_div_gcd hc
  constructor
  · rintro ⟨K,hK⟩
    have hE:Z/c*B=A/c*K:=by
      apply Nat.eq_of_mul_eq_mul_right hc
      calc
        _=(Z/c*c)*B:=by ring
        _=Z*B:=by rw [hZc]
        _=A*K:=hK
        _= (A/c*c)*K:=congrArg (fun v=>v*K) hAc.symm
        _=A/c*K*c:=by ring
    exact hC.dvd_of_dvd_mul_left ⟨K,hE⟩
  · rintro ⟨K,hK⟩
    exact ⟨Z/c*K,by
      calc
        _=Z/c*c*(A/c*K):=by rw [hZc,hK]
        _=A/c*c*(Z/c*K):=by ring
        _=A*(Z/c*K):=by rw [hAc]⟩

theorem lock_divides_other_row {n m Z p L R:ℕ} (hp:p.Prime) (hL:0<L)
    (hR:0<R) (hC:p.Coprime R) (hm:m=p^(L-1)*R) (hEq:n*sig m=m*Z):
    G p L/(Nat.gcd (G p L) Z)∣R:=by
  have hSig:sig m=G p L*sig R:=by
    rw [hm,sigmul (hC.pow_left _),gpow hp,show L-1+1=L by omega]
  have hD:G p L∣Z*m:=by
    refine ⟨n*sig R,?_⟩
    rw [mul_comm Z m,←hEq,hSig];ring
  have hM: G p L/(Nat.gcd (G p L) Z)∣m:=(reduce_lock (Gpos _ _ hL)).mp hD
  have hd:G p L/(Nat.gcd (G p L) Z)∣G p L:=Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hc: (G p L/(Nat.gcd (G p L) Z)).Coprime (p^(L-1)):=
    (RankThreeSaturationHigh.geom_coprime_pow hp hL).of_dvd_left hd
  rw [hm] at hM
  exact hc.dvd_of_dvd_mul_left hM

/-- The period of a paid row is bounded by the unpaid geometric
remainder, using pigeonhole on geometric sums modulo that
remainder. No prime factorization of the remainder is needed. -/
theorem period_le_remainder {p L Z g:ℕ} (hp:p.Prime) (hL:0<L)
    (hg:0<g) (hGate:∀j:ℕ,G p L∣Z*G p j↔g∣j):
    g≤G p L/(Nat.gcd (G p L) Z):=by
  let A:=G p L
  let B:=A/(Nat.gcd A Z)
  have hA:0<A:=Gpos _ _ hL
  have hBdiv:B∣A:=Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hB:0<B:=Nat.pos_of_dvd_of_pos hBdiv hA
  have hC:B.Coprime p:=by
    have h: B.Coprime (p^1):=(RankThreeSaturationHigh.geom_coprime_pow (j:=1) hp hL).of_dvd_left hBdiv
    simpa using h
  have hG:∀j:ℕ,B∣G p j↔g∣j:=fun j=>(reduce_lock (B:=G p j) hA).symm.trans (hGate j)
  have hCards:(range B).card<(range (B+1)).card:=by simp
  obtain ⟨i,hi,j,hj,hij,hmod⟩:=exists_ne_map_eq_of_card_lt_of_maps_to hCards
    (f:=fun x=>G p x%B) (fun x hx=>mem_range.mpr (Nat.mod_lt _ hB))
  have hI:i<B+1:=mem_range.mp hi
  have hJ:j<B+1:=mem_range.mp hj
  have helper (x y:ℕ) (hxy:x<y) (hy:y≤B) (hMod:G p x ≡ G p y [MOD B]):g≤B:=by
    let d:=y-x
    have hd:0<d:=by unfold d;omega
    have hGeom (t:ℕ):G p (x+t)=G p x+p^x*G p t:=by
      induction t with
      | zero=>simp [G]
      | succ t ih=>rw [show x+(t+1)=x+t+1 by omega,Gsucc,Gsucc,ih,pow_add];ring
    have hEq:y=x+d:=by unfold d;omega
    have hM:G p x ≡ G p x+p^x*G p d [MOD B]:=by rwa [←hGeom,←hEq]
    have hZero:0 ≡ p^x*G p d [MOD B]:=Nat.ModEq.add_left_cancel (Nat.ModEq.refl (G p x)) (by simpa using hM : G p x+0 ≡ G p x+p^x*G p d [MOD B])
    have hD:B∣p^x*G p d:=Nat.modEq_zero_iff_dvd.mp hZero.symm
    have hDG:B∣G p d:=(hC.pow_right _).dvd_of_dvd_mul_left hD
    exact (Nat.le_of_dvd hd ((hG d).mp hDG)).trans (by unfold d;omega)
  rcases lt_or_gt_of_ne hij with h|h
  · exact helper i j h (by omega) hmod
  · exact helper j i h (by omega) hmod.symm

#print axioms reduce_lock
#print axioms lock_divides_other_row
#print axioms period_le_remainder
end RevisitLockRemainder
