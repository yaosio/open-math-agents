import RevisitReversibleInduction
import RevisitMinimumRow
namespace RevisitComponentNormalization
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 9000000

theorem reverse_path {p e Z E W:ℕ} (hp:p.Prime)
    (h:RevisitMinimalDecomposition.Path p e Z E W)
    {n R:ℕ} (hR:0<R) (hC:p.Coprime R):
    Reach n (p^E*R) W→Reach n (p^e*R) Z:=by
  induction h with
  | nil e Z=>exact id
  | @cons e Z d V E W hd hDiv hGate hPay hEq hTail ih=>
    intro hReach
    have hPrev:=ih hReach
    have hForm:p^(e+d)*R=(p^e*R)*p^d:=by rw [pow_add];ring
    exact Reach.down hPrev ⟨p,e,d,R,hp,hd,hR,hC,rfl,hForm,hDiv,hPay,hEq⟩

/-- A jump all the way down to the minimum helper row is reachable
by reversing canonical edges. At the endpoint all other target
deficits weakly decrease. Intermediate canonical inverse moves
need not preserve protection, so the whole jump matters. -/
theorem reverse_minimum_helper {n m Z p L R g:ℕ} (hn:0<n) (h:Reach n m Z)
    (hp:p.Prime) (hL:0<L) (hR:0<R) (hC:p.Coprime R)
    (hm:m=p^(L-1)*R) (hnp:n.Coprime p) (hg:0<g) (hgL:g∣L) (hgLt:g<L)
    (hGate:∀j:ℕ,G p L∣Z*G p j↔g∣j):
    ∃M W:ℕ,Reach n M W∧M<m∧Nat.gcd n W∣Nat.gcd n Z∧
      (∀ r : ℕ, r≠p → v r W≤v r Z):=by
  have hZ:0<Z:=(invariant hn h).2.1
  obtain ⟨C,U,hCeq,hZeq,hRow⟩:=RevisitMinimumRow.minimum_ledger hg hgL hGate
  let d:=L-g
  let e:=g-1
  let W:=U*p^d
  let M:=p^e*R
  have hd:0<d:=by unfold d;omega
  have hE:e+d=L-1:=by unfold e d;omega
  have hU:0<U:=by
    by_contra! hh
    have he:U=0:=by omega
    rw [he,mul_zero] at hZeq
    omega
  have hC0:0<C:=by
    by_contra! hh
    have he:C=0:=by omega
    rw [he,zero_mul] at hZeq
    omega
  have hW:0<W:=Nat.mul_pos hU (pow_pos hp.pos _)
  have hPay:p^d∣W:=by unfold W;exact dvd_mul_left _ _
  have hEq:W*G p (e+d+1)=Z*p^d*G p (e+1):=by
    rw [show e+d+1=L by unfold e d;omega,show e+1=g by unfold e;omega]
    exact hRow.symm
  have hPath:=RevisitMinimalDecomposition.decompose hp d hW hPay hEq
  rw [hm,←hE] at h
  have hReach:=reverse_path hp hPath hR hC h
  have hM:0<M:=Nat.mul_pos (pow_pos hp.pos _) hR
  have hMform:m=M*p^d:=by rw [hm,←hE,pow_add];unfold M;ring
  have hLt:M<m:=by
    rw [hMform]
    have hh:=Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ hp.one_lt hd.ne') hM
    simpa using hh
  have hGcd:Nat.gcd n W∣Nat.gcd n Z:=by
    apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have hD:Nat.gcd n W∣U*p^d:=Nat.gcd_dvd_right _ _
    have hN:Nat.gcd n W∣n:=Nat.gcd_dvd_left _ _
    have hCp:(Nat.gcd n W).Coprime (p^d):=(hnp.pow_right _).of_dvd_left hN
    have hU:=hCp.dvd_of_dvd_mul_right hD
    rw [hZeq];exact hU.trans (dvd_mul_left _ _)
  refine ⟨M,W,hReach,hLt,hGcd,?_⟩
  intro r hr
  unfold W
  rw [v_mul hU (pow_pos hp.pos _),v_qpow hp,if_neg hr,add_zero,hZeq,v_mul hC0 hU]
  omega

/-- Every reachable state admits another reachable state with no
larger target gcd in divisibility order and all helper rows rigid.
This narrows the one-defect induction without assuming monotonic
permanent-clear paths. -/
theorem normalized_component {n m Z:ℕ} (hn:0<n) (h:Reach n m Z):
    ∃M W:ℕ,Reach n M W∧Nat.gcd n W∣Nat.gcd n Z∧
      (∀ p L R : ℕ, p.Prime → 0<L → 0<R → p.Coprime R → M=p^(L-1)*R → n.Coprime p →
        ∀ j : ℕ, G p L ∣ W*G p j ↔ L ∣ j):=by
  classical
  let P (M:ℕ):Prop:=∃W:ℕ,Reach n M W∧Nat.gcd n W∣Nat.gcd n Z
  have hExists:∃M,P M:=⟨m,Z,h,dvd_refl _⟩
  let M:=Nat.find hExists
  obtain ⟨W,hReach,hGcd⟩:=Nat.find_spec hExists
  refine ⟨M,W,hReach,hGcd,?_⟩
  intro p L R hp hL hR hC hM hnp
  obtain ⟨g,hg,hgL,hGate⟩:=RevisitLockedGate.exists_locked_gate (Z:=W) hp hL
  have he:g=L:=by
    by_contra! hne
    have hLt:g<L:=lt_of_le_of_ne (Nat.le_of_dvd hL hgL) hne
    obtain ⟨M',W',hR',hLt',hGcd',hVal⟩:=reverse_minimum_helper hn hReach hp hL hR hC hM hnp hg hgL hLt hGate
    have hP:P M':=⟨W',hR',hGcd'.trans hGcd⟩
    have hMin:M≤M':=Nat.find_min' hExists hP
    omega
  simpa [he] using hGate

#print axioms reverse_path
#print axioms reverse_minimum_helper
#print axioms normalized_component
end RevisitComponentNormalization
