import RevisitParityCatalyst
namespace RevisitRowReplacement
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 10000000

/-- All paid replacements of one row are reachable in its
reversible component. This is the exact coordinate-line
version of arbitrary-jump normalization. -/
theorem replace {n p e E Z W R:ℕ} (hp:p.Prime) (hZ:0<Z) (hW:0<W)
    (hR:0<R) (hC:p.Coprime R) (h:Reach n (p^e*R) Z)
    (hEq:Z*p^e*G p (E+1)=W*p^E*G p (e+1)):
    Reach n (p^E*R) W:=by
  by_cases he:e≤E
  · let d:=E-e
    have hEd:e+d=E:=by unfold d;omega
    have hEq':Z*G p (e+d+1)=W*p^d*G p (e+1):=by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos e)
      rw [hEd]
      calc
        _=Z*p^e*G p (E+1):=by ring
        _=W*p^E*G p (e+1):=hEq
        _=W*p^d*G p (e+1)*p^e:=by rw [←hEd,pow_add];ring
    have hD:p^d∣Z*G p (e+d+1):=⟨W*G p (e+1),by rw [hEq'];ring⟩
    have hPay:p^d∣Z:=((RankThreeSaturationHigh.geom_coprime_pow hp (by omega:0<e+d+1)).symm).dvd_of_dvd_mul_right hD
    have hPath:=RevisitMinimalDecomposition.decompose hp d hZ hPay hEq'
    have hReach:=RevisitOneDefectOptimum.forward_path hp hPath hR hC h
    rwa [hEd] at hReach
  · let d:=e-E
    have hEd:E+d=e:=by unfold d;omega
    have hEq':W*G p (E+d+1)=Z*p^d*G p (E+1):=by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos E)
      rw [hEd]
      calc
        _=W*p^E*G p (e+1):=by ring
        _=Z*p^e*G p (E+1):=hEq.symm
        _=Z*p^d*G p (E+1)*p^E:=by rw [←hEd,pow_add];ring
    have hD:p^d∣W*G p (E+d+1):=⟨Z*G p (E+1),by rw [hEq'];ring⟩
    have hPay:p^d∣W:=((RankThreeSaturationHigh.geom_coprime_pow hp (by omega:0<E+d+1)).symm).dvd_of_dvd_mul_right hD
    have hPath:=RevisitMinimalDecomposition.decompose hp d hW hPay hEq'
    rw [←hEd] at h
    exact RevisitComponentNormalization.reverse_path hp hPath hR hC h

theorem replace_length {n p L K Z W R:ℕ} (hp:p.Prime) (hL:0<L) (hK:0<K)
    (hZ:0<Z) (hW:0<W) (hR:0<R) (hC:p.Coprime R)
    (h:Reach n (p^(L-1)*R) Z)
    (hEq:Z*p^L*G p K=W*p^K*G p L):
    Reach n (p^(K-1)*R) W:=by
  have he:Z*p^(L-1)*G p ((K-1)+1)=W*p^(K-1)*G p ((L-1)+1):=by
    rw [show K-1+1=K by omega,show L-1+1=L by omega]
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    calc
      _=Z*(p^(L-1)*p)*G p K:=by ring
      _=Z*p^L*G p K:=by rw [←pow_succ,show L-1+1=L by omega]
      _=W*p^K*G p L:=hEq
      _=W*(p^(K-1)*p)*G p L:=by rw [←pow_succ,show K-1+1=K by omega]
      _=_:=by ring
  exact replace hp hZ hW hR hC h he

#print axioms replace
#print axioms replace_length
end RevisitRowReplacement
