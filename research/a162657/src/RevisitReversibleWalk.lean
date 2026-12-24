import RevisitReverseGate
import RevisitPrimePowerBound
namespace RevisitReversibleWalk
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000

/-- A canonical paid edge between two states, oriented by
increasing the single row. -/
def Edge (m Z M W:ℕ):Prop :=
  ∃p e d R:ℕ,p.Prime∧0<d∧0<R∧p.Coprime R∧m=p^e*R∧
    M=m*p^d∧d∣e+1∧p^d∣Z∧Z*G p (e+d+1)=W*p^d*G p (e+1)

/-- Allow inverses of canonical edges. This can retract a
previously spent factor without restarting at the initial state. -/
inductive Reach (n:ℕ):ℕ→ℕ→Prop
  | start:Reach n 1 n
  | up {m Z M W:ℕ}:Reach n m Z→Edge m Z M W→Reach n M W
  | down {m Z M W:ℕ}:Reach n M W→Edge m Z M W→Reach n m Z

theorem bound_from_support {n m Z:ℕ} (hn:0<n) (hm:0<m) (hZ:0<Z)
    (hEq:n*sig m=m*Z) (hS:∀r∈m.primeFactors,r≤4*n^2):Z≤4*n^2:=by
  have hB:=RevisitPaidWalk.ratio_sq_stock hm (by positivity:0<4*n^2) hS
  have hRatio:(sig m:ℚ)/m=(Z:ℚ)/n:=by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    exact_mod_cast (show sig m*n=Z*m by rw [mul_comm (sig m),hEq,mul_comm])
  rw [hRatio,div_pow] at hB
  have hh:=(div_le_iff₀ (by positivity:0<(n:ℚ)^2)).mp hB
  push_cast at hh
  have hZQ:0<(Z:ℚ):=by exact_mod_cast hZ
  have hNQ:0<(4*(n:ℚ)^2):=by positivity
  by_contra! h
  have hlt:(4*(n:ℚ)^2)<Z:=by exact_mod_cast h
  nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos hZQ hNQ)]

theorem edge_forward {n m Z M W:ℕ} (hZ:0<Z) (hEq:n*sig m=m*Z)
    (h:Edge m Z M W):0<M∧0<W∧n*sig M=M*W:=by
  obtain ⟨p,e,d,R,hp,hd,hR,hC,hm,hM,_,_,hRow⟩:=h
  rw [hM]
  refine ⟨?_,?_,RevisitPaidTransition.ledger_step hp hR hC hm hEq hRow⟩
  · rw [hm];exact Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) hR) (pow_pos hp.pos _)
  · exact lt_trans hZ (RevisitPaidTransition.stock_increase hp.two_le hd hZ hRow)

theorem edge_backward {n m Z M W:ℕ} (hn:0<n) (hW:0<W)
    (hEq:n*sig M=M*W) (h:Edge m Z M W):0<m∧0<Z∧n*sig m=m*Z:=by
  obtain ⟨p,e,d,R,hp,hd,hR,hC,hm,hM,_,_,hRow⟩:=h
  have hm0:0<m:=by rw [hm];exact Nat.mul_pos (pow_pos hp.pos _) hR
  have hZ:0<Z:=by
    by_contra! h
    have he:Z=0:=by omega
    rw [he,zero_mul] at hRow
    have hpw:0<W*p^d*G p (e+1):=Nat.mul_pos (Nat.mul_pos hW (pow_pos hp.pos _)) (Gpos _ _ (by omega))
    omega
  have hMform:M=p^(e+d)*R:=by rw [hM,hm,pow_add];ring
  have hs:sig m=G p (e+1)*sig R:=by rw [hm,sigmul (hC.pow_left _),gpow hp]
  have hs':sig M=G p (e+d+1)*sig R:=by rw [hMform,sigmul (hC.pow_left _),gpow hp]
  refine ⟨hm0,hZ,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Gpos p (e+d+1) (by omega))
  calc
    _=n*sig M*G p (e+1):=by rw [hs,hs'];ring
    _=M*W*G p (e+1):=by rw [hEq]
    _=m*(W*p^d*G p (e+1)):=by rw [hM];ring
    _=m*Z*G p (e+d+1):=by rw [←hRow];ring

/-- Reversible reachability does not lose the global residual
bound. Even at an intermediate reverse step, support stays
within the same fixed bound as monotone paths. -/
theorem invariant {n m Z:ℕ} (hn:0<n) (h:Reach n m Z):
    0<m∧0<Z∧n*sig m=m*Z∧Z≤4*n^2∧∀r∈m.primeFactors,r≤4*n^2:=by
  induction h with
  | start=>exact ⟨by decide,hn,by simp [sig],by nlinarith,by simp⟩
  | @up m Z M W h hEdge ih=>
    obtain ⟨hm,hZ,hLedger,hBound,hSupp⟩:=ih
    obtain ⟨hM,hW,hNew⟩:=edge_forward hZ hLedger hEdge
    have hS:∀r∈M.primeFactors,r≤4*n^2:=by
      obtain ⟨p,e,d,R,hp,hd,hR,hC,hForm,hMform,hDiv,hPay,hRow⟩:=hEdge
      intro r hr
      obtain ⟨hrP,hrD,_⟩:=Nat.mem_primeFactors.mp hr
      rw [hMform] at hrD
      rcases hrP.dvd_mul.mp hrD with hOld|hNew'
      · exact hSupp r (Nat.mem_primeFactors.mpr ⟨hrP,hOld,hm.ne'⟩)
      · have he:r=p:=(Nat.prime_dvd_prime_iff_eq hrP hp).mp (hrP.dvd_of_dvd_pow hNew')
        subst r
        exact (Nat.le_of_dvd hZ ((dvd_pow_self p hd.ne').trans hPay)).trans hBound
    exact ⟨hM,hW,hNew,bound_from_support hn hM hW hNew hS,hS⟩
  | @down m Z M W h hEdge ih=>
    obtain ⟨hM,hW,hLedger,hBound,hSupp⟩:=ih
    obtain ⟨hm,hZ,hNew⟩:=edge_backward hn hW hLedger hEdge
    have hS:∀r∈m.primeFactors,r≤4*n^2:=by
      obtain ⟨p,e,d,R,hp,hd,hR,hC,hForm,hMform,hDiv,hPay,hRow⟩:=hEdge
      intro r hr
      obtain ⟨hrP,hrD,_⟩:=Nat.mem_primeFactors.mp hr
      apply hSupp r
      exact Nat.mem_primeFactors.mpr ⟨hrP,hrD.trans (hMform ▸ dvd_mul_right m (p^d)),hM.ne'⟩
    exact ⟨hm,hZ,hNew,bound_from_support hn hm hZ hNew hS,hS⟩

/-- Reversible paths also retain the per-row polynomial bound.
Downward edges decrease all prime exponents, so no new large
prime power can appear on one. -/
theorem power_bound {n m Z:ℕ} (hn:0<n) (h:Reach n m Z):
    ∀ r : ℕ, r.Prime → r ^ (v r m) ≤ (4*n^2)^2 := by
  induction h with
  | start=>
    intro r hr
    have hC:1≤4*n^2:=Nat.succ_le_of_lt (by positivity)
    simp [v]
    exact Nat.one_le_pow _ _ hC
  | @up m Z M W h hEdge ih=>
    obtain ⟨hm0,hZ0,_,hZ,_⟩:=invariant hn h
    obtain ⟨p,e,d,R,hp,hd,hR,hC,hm,hM,hD,hPay,hEq⟩:=hEdge
    intro r hr
    rw [hM]
    have hLeg:p^d*G p (e+1)∣Z*G p (e+1+d):=by
      rw [show e+1+d=e+d+1 by omega,hEq]
      exact ⟨W,by ring⟩
    have hRewrite:p^d*(G p (e+1)/G p d)∣Z:=
      (RevisitGeometricRewrite.rewrite_iff hp hd hD).mp hLeg
    have hPZ:p^(e+1)≤Z:=(RevisitPrimePowerBound.consume_lower hp hd (by omega) hD).trans (Nat.le_of_dvd hZ0 hRewrite)
    by_cases he:r=p
    · subst r
      have hVR:v p R=0:=factorization_coprime_zero hp hC
      have hVm:v p m=e:=by rw [hm,v_mul (pow_pos hp.pos _) hR,v_qpow hp,hVR];simp
      rw [v_mul hm0 (pow_pos hp.pos _),hVm,v_qpow hp]
      simp only [if_pos rfl]
      have hdL:d≤e+1:=Nat.le_of_dvd (by omega) hD
      have hE:e+d≤2*(e+1):=by omega
      calc
        _≤p^(2*(e+1)):=Nat.pow_le_pow_right hp.pos hE
        _=(p^(e+1))^2:=by rw [mul_comm,pow_mul]
        _≤Z^2:=Nat.pow_le_pow_left hPZ _
        _≤_:=Nat.pow_le_pow_left hZ _
    · rw [v_mul hm0 (pow_pos hp.pos _),v_qpow hp,if_neg he,add_zero]
      exact ih r hr
  | @down m Z M W h hEdge ih=>
    obtain ⟨p,e,d,R,hp,hd,hR,hC,hm,hM,hD,hPay,hEq⟩:=hEdge
    intro r hr
    have hpos:0<m:=Nat.mul_pos (pow_pos hp.pos _) hR |> fun h=>hm.symm ▸ h
    have hle:v r m≤v r M:=by
      rw [hM,v_mul hpos (pow_pos hp.pos _)]
      omega
    exact (Nat.pow_le_pow_right hr.pos hle).trans (ih r hr)

theorem sound {n m Z:ℕ} (hn:0<n) (h:Reach n m Z) (hAccept:n.Coprime Z):Den m=n:=by
  obtain ⟨hm,hZ,hEq,_,_⟩:=invariant hn h
  have hRatio:(sig m:ℚ)/m=(Z:ℚ)/n:=by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    exact_mod_cast (show sig m*n=Z*m by rw [mul_comm (sig m),hEq,mul_comm])
  unfold Den
  rw [hRatio,den_gcd hn,hAccept.gcd_eq_one,Nat.div_one]

#print axioms invariant
#print axioms power_bound
#print axioms sound
end RevisitReversibleWalk
