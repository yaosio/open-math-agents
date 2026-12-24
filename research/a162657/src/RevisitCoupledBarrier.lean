import RevisitCoupledPredecessor
import RevisitMaxDefect
namespace RevisitCoupledBarrier
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 9000000

/-- A coupled successor is a valid four-step detour. At the
maximal one-defect stock, such a move must restore the
cleared prime and cannot consume all of the unfinished
prime stock. This is an additional restriction beyond
single-row moves. -/
theorem coupled_max_barrier {n p t x y r R D c k L:ℕ} (hn:0<n)
    (hp:p.Prime) (ht:t.Prime) (hne:p≠t)
    (hx:x.Prime) (hy:y.Prime) (hr:r.Prime)
    (hxy:x≠y) (hxr:x≠r) (hyr:y≠r)
    (hR:0<R) (hxR:x.Coprime R) (hyR:y.Coprime R) (hrR:r.Coprime R)
    (hL:2≤L) (hY:y=G x L) (hD:2*D=x*G x (L-1)) (hc:r+1=2*c)
    (h:Reach n (x^(L-2)*R) (D*r*k))
    (hT:v t (D*r*k)=0) (hP:0<v p (D*r*k))
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤D*r*k):
    t∣D+1∧v p D<v p (D*r*k):=by
  have hW:0<D*r*k:=(invariant hn h).2.1
  have hD0:0<D:=by
    by_contra! h
    have he:D=0:=by omega
    rw [he,zero_mul,zero_mul] at hW
    omega
  have hk:0<k:=by
    by_contra! h
    have he:k=0:=by omega
    rw [he,mul_zero] at hW
    omega
  have hUp:= (RevisitCoupledPredecessor.coupled_equiv_general hx hy hr hxy hxr hyr hR hxR hyR hrR hL hY hD hc).mpr h
  have hGrow:D*r*k<(D+1)*r*k:=Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega:D<D+1) hr.pos) hk
  have hT0:¬t∣D*r*k:=by
    intro hd
    have hh:=ht.factorization_pos_of_dvd hW.ne' hd
    change 0<v t (D*r*k) at hh
    omega
  have hTrk:¬t∣r*k:=fun h=>hT0 (by simpa [mul_assoc] using dvd_mul_of_dvd_right h D)
  have hTnext:t∣D+1:=by
    by_contra! hNo
    have hNo':¬t∣(D+1)*r*k:=by
      rw [mul_assoc]
      exact fun h=>(ht.dvd_mul.mp h).elim hNo hTrk
    have hZero:v t ((D+1)*r*k)=0:=Nat.factorization_eq_zero_of_not_dvd hNo'
    have hBound:=hMax _ _ hUp (Or.inr hZero)
    omega
  have hPnext:0<v p (r*k):=by
    by_contra! hNo
    have h0:v p (r*k)=0:=by omega
    have hNop:¬p∣r*k:=by
      intro hd
      have hh:=hp.factorization_pos_of_dvd (Nat.mul_pos hr.pos hk).ne' hd
      change 0<v p (r*k) at hh
      omega
    have hPW:p∣D*r*k:=(hp.dvd_iff_one_le_factorization hW.ne').mpr (show 1≤v p (D*r*k) by omega)
    have hPD:p∣D:=by
      rw [mul_assoc] at hPW
      exact (hp.dvd_mul.mp hPW).resolve_right hNop
    have hNo':¬p∣D+1:=by
      intro hd
      have hOne:=Nat.dvd_sub hd hPD
      exact hp.not_dvd_one (by simpa using hOne)
    have hNew:¬p∣(D+1)*r*k:=by
      rw [mul_assoc]
      exact fun hh=>(hp.dvd_mul.mp hh).elim hNo' hNop
    have hZero:v p ((D+1)*r*k)=0:=Nat.factorization_eq_zero_of_not_dvd hNew
    have hBound:=hMax _ _ hUp (Or.inl hZero)
    omega
  refine ⟨hTnext,?_⟩
  rw [mul_assoc,v_mul hD0 (Nat.mul_pos hr.pos hk)]
  omega

#print axioms coupled_max_barrier
end RevisitCoupledBarrier
