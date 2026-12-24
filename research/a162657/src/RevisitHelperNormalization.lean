import RevisitMinimumRow
import ArbitraryPrimeTower
namespace RevisitHelperNormalization
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformPoweredDescendantSteering
set_option maxHeartbeats 9000000

/-- An off-target helper can be decreased to its minimum possible
length without reintroducing any cleared target. The same
statement applies to all paid states, not only reachable ones. -/
theorem smaller_paid {n m Z p e R g:ℕ} (hn:0<n) (hZ:0<Z)
    (hp:p.Prime) (hR:0<R) (hC:p.Coprime R) (hm:m=p^e*R)
    (hLedger:n*sig m=m*Z) (hnp:n.Coprime p)
    (hg:0<g) (hgL:g∣e+1) (hgLt:g<e+1)
    (hGate:∀j:ℕ,G p (e+1)∣Z*G p j↔g∣j):
    ∃M W:ℕ,0<M∧M<m∧M∣m∧0<W∧n*sig M=M*W∧
      Nat.gcd n W∣Nat.gcd n Z∧(∀r:ℕ,r≠p→v r M=v r m):=by
  obtain ⟨W,hRow,hGcd⟩:=RevisitMinimumRow.minimum_preserves hg hgL hGate hnp
  let d:=e+1-g
  let M:=p^(g-1)*R
  have hM:0<M:=Nat.mul_pos (pow_pos hp.pos _) hR
  have hd:0<d:=by unfold d;omega
  have hE:g-1+d=e:=by unfold d;omega
  have hForm:m=M*p^d:=by rw [hm];unfold M;rw [show p^e=p^(g-1)*p^d by rw [←pow_add,hE]];ring
  have hLt:M<m:=by
    rw [hForm]
    have hP:1<p^d:=one_lt_pow₀ hp.one_lt hd.ne'
    have h:=Nat.mul_lt_mul_of_pos_left hP hM
    simpa using h
  have hW:0<W:=by
    by_contra! h
    have he:W=0:=by omega
    rw [he,zero_mul] at hRow
    have hpos:0<Z*p^(e+1-g)*G p g:=Nat.mul_pos (Nat.mul_pos hZ (pow_pos hp.pos _)) (Gpos _ _ hg)
    omega
  have hSig:sig m=G p (e+1)*sig R:=by rw [hm,sigmul (hC.pow_left _),gpow hp]
  have hSigM:sig M=G p g*sig R:=by
    unfold M
    rw [sigmul (hC.pow_left _),gpow hp,show g-1+1=g by omega]
  have hNew:n*sig M=M*W:=by
    apply Nat.eq_of_mul_eq_mul_right (Gpos p (e+1) (by omega))
    calc
      _=n*sig m*G p g:=by rw [hSig,hSigM];ring
      _=m*Z*G p g:=by rw [hLedger]
      _=M*(Z*p^d*G p g):=by rw [hForm];ring
      _=M*W*G p (e+1):=by rw [show d=e+1-g from rfl,hRow];ring
  refine ⟨M,W,hM,hLt,hForm ▸ dvd_mul_right M (p^d),hW,hNew,hGcd,?_⟩
  intro r hr
  rw [hForm,v_mul hM (pow_pos hp.pos _),v_qpow hp,if_neg hr,add_zero]

/-- In a numerically smallest witness for a target, every
off-target prime has a completely rigid row: the unique lock
equals its full length. Otherwise decreasing just that helper
gives a strictly smaller witness of the same target. -/
theorem minimal_helper_rigid {n m p e R:ℕ} (hn:0<n) (hm0:0<m) (hD:Den m=n)
    (hMin:∀M:ℕ,0<M→Den M=n→m≤M)
    (hp:p.Prime) (hR:0<R) (hC:p.Coprime R) (hm:m=p^e*R) (hnp:n.Coprime p):
    ∃Z:ℕ,0<Z∧n*sig m=m*Z∧
      (∀j:ℕ,G p (e+1)∣Z*G p j↔e+1∣j):=by
  obtain ⟨Z,hZ,hEq,hAccept⟩:=ArbitraryPrimeTower.ledger_of_den hm0 hD
  obtain ⟨g,hg,hgL,hGate⟩:=RevisitLockedGate.exists_locked_gate hp (by omega:0<e+1)
  have hLe:g≤e+1:=Nat.le_of_dvd (by omega) hgL
  have he:g=e+1:=by
    by_contra! h
    have hLt:g<e+1:=by omega
    obtain ⟨M,W,hM,hSmall,hDiv,hW,hNew,hGcd,hV⟩:=
      smaller_paid hn hZ hp hR hC hm hEq hnp hg hgL hLt hGate
    have hCopr:n.Coprime W:=by
      rw [Nat.Coprime]
      rw [hAccept.gcd_eq_one] at hGcd
      exact Nat.dvd_one.mp hGcd
    have hRatio:(sig M:ℚ)/M=(W:ℚ)/n:=by
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      exact_mod_cast (show sig M*n=W*M by rw [mul_comm (sig M),hNew,mul_comm])
    have hNewDen:Den M=n:=by unfold Den;rw [hRatio,den_gcd hn,hCopr.gcd_eq_one,Nat.div_one]
    have hMin':=hMin M hM hNewDen
    omega
  exact ⟨Z,hZ,hEq,by simpa [he] using hGate⟩

#print axioms smaller_paid
#print axioms minimal_helper_rigid
end RevisitHelperNormalization
