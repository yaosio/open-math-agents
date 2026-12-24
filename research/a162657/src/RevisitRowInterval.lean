import RevisitReverseGate
namespace RevisitRowInterval
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000

/-- Along any paid movement of a single prime row, the entire
locked-divisor condition is invariant. The lock depends only
on the other rows, not on the current length. -/
theorem gate_invariant {p L d Z W:ℕ} (hp:p.Prime) (hL:0<L)
    (hEq:Z*G p (L+d)=W*p^d*G p L) (j:ℕ):
    G p L∣Z*G p j ↔ G p (L+d)∣W*G p j :=by
  have hG1:=Gpos p L hL
  have hG2:=Gpos p (L+d) (by omega)
  constructor
  · rintro ⟨K,hK⟩
    have hE: p^d*(W*G p j)=G p (L+d)*K:=by
      apply Nat.eq_of_mul_eq_mul_right hG1
      calc
        _=W*p^d*G p L*G p j:=by ring
        _=Z*G p (L+d)*G p j:=by rw [hEq]
        _=(Z*G p j)*G p (L+d):=by ring
        _=G p (L+d)*K*G p L:=by rw [hK];ring
    have hD:G p (L+d)∣p^d*(W*G p j):=⟨K,hE⟩
    exact (RankThreeSaturationHigh.geom_coprime_pow hp (by omega:0<L+d)).dvd_of_dvd_mul_left hD
  · rintro ⟨K,hK⟩
    refine ⟨p^d*K,?_⟩
    apply Nat.eq_of_mul_eq_mul_right hG2
    calc
      _=Z*G p (L+d)*G p j:=by ring
      _=W*p^d*G p L*G p j:=by rw [hEq]
      _=W*G p j*(p^d*G p L):=by ring
      _=G p L*(p^d*K)*G p (L+d):=by rw [hK];ring

theorem gate_unchanged {p L d Z W g:ℕ} (hp:p.Prime) (hL:0<L)
    (hEq:Z*G p (L+d)=W*p^d*G p L)
    (hGate:∀j:ℕ,G p L∣Z*G p j↔g∣j):
    ∀j:ℕ,G p (L+d)∣W*G p j↔g∣j:=by
  intro j
  exact (gate_invariant hp hL hEq j).symm.trans (hGate j)

/-- The total exponent capacity (current exponent plus residual
p-valuation) is constant along a row. -/
theorem capacity_invariant {p L d Z W:ℕ} (hp:p.Prime) (hL:0<L)
    (hZ:0<Z) (hW:0<W) (hEq:Z*G p (L+d)=W*p^d*G p L):
    v p Z=v p W+d:=by
  have hG1:=Gpos p L hL
  have hG2:=Gpos p (L+d) (by omega)
  have hV1:v p (G p L)=0:=factorization_coprime_zero hp (by simpa using (RankThreeSaturationHigh.geom_coprime_pow (j:=1) hp hL).symm)
  have hV2:v p (G p (L+d))=0:=factorization_coprime_zero hp (by simpa using (RankThreeSaturationHigh.geom_coprime_pow (j:=1) hp (by omega:0<L+d)).symm)
  have hE:=congrArg (v p) hEq
  rw [v_mul hZ hG2,v_mul (Nat.mul_pos hW (pow_pos hp.pos _)) hG1,v_mul hW (pow_pos hp.pos _),v_qpow hp,if_pos rfl,hV1,hV2,add_zero,add_zero] at hE
  exact hE

theorem forward_length_iff {p L d Z g:ℕ} (hp:p.Prime) (hL:0<L) (hZ:0<Z)
    (hgL:g∣L) (hGate:∀j:ℕ,G p L∣Z*G p j↔g∣j):
    (∃W:ℕ,Z*G p (L+d)=W*p^d*G p L) ↔ g∣(L+d)∧L+d≤L+v p Z:=by
  constructor
  · rintro ⟨W,hW⟩
    have hLeg:p^d*G p L∣Z*G p (L+d):=⟨W,by rw [hW];ring⟩
    obtain ⟨hPay,hD⟩:=(RevisitLockedGate.move_iff hp hL hgL hGate).mp hLeg
    exact ⟨Nat.dvd_add hgL hD,by have hh:d≤v p Z:=(hp.pow_dvd_iff_le_factorization hZ.ne').mp hPay;omega⟩
  · rintro ⟨hD,hB⟩
    have hd:g∣d:=by have hh:=Nat.dvd_sub hD hgL;simpa using hh
    have hPay:p^d∣Z:=(hp.pow_dvd_iff_le_factorization hZ.ne').mpr (show d≤v p Z by omega)
    obtain ⟨W,hW⟩:=(RevisitLockedGate.move_iff hp hL hgL hGate).mpr ⟨hPay,hd⟩
    exact ⟨W,by rw [hW];ring⟩

/-- For fixed other rows all feasible lengths are exactly a
single finite interval of multiples of the same gate. This
includes shorter rows, not just the monotone construction. -/
theorem length_interval {p L Z g K:ℕ} (hp:p.Prime) (hL:0<L) (hK:0<K) (hZ:0<Z)
    (hgL:g∣L) (hGate:∀j:ℕ,G p L∣Z*G p j↔g∣j):
    (∃W:ℕ,Z*p^L*G p K=W*p^K*G p L) ↔
      g∣K∧K≤L+v p Z:=by
  by_cases h: L≤K
  · let d:=K-L
    have hKd:K=L+d:=by unfold d;omega
    rw [hKd]
    have hEq:(∃W:ℕ,Z*p^L*G p (L+d)=W*p^(L+d)*G p L) ↔
      (∃W:ℕ,Z*G p (L+d)=W*p^d*G p L):=by
      constructor
      · rintro ⟨W,hW⟩
        refine ⟨W,Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos L) ?_⟩
        rw [pow_add] at hW
        calc
          _=Z*p^L*G p (L+d):=by ring
          _=W*(p^L*p^d)*G p L:=hW
          _=W*p^d*G p L*p^L:=by ring
      · rintro ⟨W,hW⟩
        refine ⟨W,?_⟩
        rw [pow_add]
        calc
          _=Z*G p (L+d)*p^L:=by ring
          _=W*p^d*G p L*p^L:=by rw [hW]
          _=W*(p^L*p^d)*G p L:=by ring
    rw [hEq]
    exact forward_length_iff hp hL hZ hgL hGate
  · let d:=L-K
    have hd:d<L:=by unfold d;omega
    have hKd:K+d=L:=by unfold d;omega
    have hEq:(∃W:ℕ,Z*p^L*G p K=W*p^K*G p L)↔
      (∃W:ℕ,Z*p^d*G p (L-d)=W*G p L):=by
      have hLK:L-d=K:=by omega
      rw [hLK]
      constructor
      · rintro ⟨W,hW⟩
        refine ⟨W,Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos K) ?_⟩
        rw [←hKd,pow_add] at hW
        calc
          _=Z*(p^K*p^d)*G p K:=by ring
          _=W*p^K*G p (K+d):=hW
          _=W*G p L*p^K:=by rw [hKd];ring
      · rintro ⟨W,hW⟩
        refine ⟨W,?_⟩
        calc
          _=Z*(p^K*p^d)*G p K:=by rw [←pow_add,hKd]
          _=Z*p^d*G p K*p^K:=by ring
          _=W*G p L*p^K:=by rw [hW]
          _=W*p^K*G p L:=by ring
    rw [hEq,RevisitReverseGate.reverse_iff hp hL hd hgL hGate]
    constructor
    · intro hD
      have hh:=Nat.dvd_sub hgL hD
      exact ⟨by simpa [show L-d=K by omega] using hh,by omega⟩
    · rintro ⟨hD,_⟩
      exact Nat.dvd_sub hgL hD

#print axioms gate_invariant
#print axioms capacity_invariant
#print axioms length_interval
end RevisitRowInterval
