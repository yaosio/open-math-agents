import RevisitGeometricRewrite
namespace RevisitDecision
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 10000000

def D (p e d:ℕ):ℕ:=p^d*(G p (e+1)/G p d)

def Legal (m Z p d:ℕ):Prop:=p.Prime∧0<d∧d∣v p m+1∧D p (v p m) d∣Z

instance (m Z p d:ℕ):Decidable (Legal m Z p d):=by unfold Legal;infer_instance

def next (m Z p d:ℕ):ℕ:=Z+Z/D p (v p m) d

def solveFrom (n:ℕ):ℕ→ℕ→ℕ→Bool
  | 0,_,Z=>decide (n.Coprime Z)
  | f+1,m,Z=>if n.Coprime Z then true else
    (List.range (Z+1)).any fun p=>(List.range (Z+1)).any fun d=>
      decide (Legal m Z p d) && solveFrom n f (m*p^d) (next m Z p d)

def solve (n:ℕ):Bool:=solveFrom n (4*n^2-n) 1 n

theorem factor_split {m p:ℕ} (hm:0<m) (hp:p.Prime):
    ∃R:ℕ,0<R∧p.Coprime R∧m=p^(v p m)*R:=by
  let e:=v p m
  let R:=m/p^e
  have hD:p^e∣m:=(hp.pow_dvd_iff_le_factorization hm.ne').mpr le_rfl
  have hEq:p^e*R=m:=Nat.mul_div_cancel' hD
  have hR:0<R:=Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hEq;exact hm.ne' hEq.symm)
  have hv:=congrArg (v p) hEq
  rw [v_mul (pow_pos hp.pos _) hR,v_qpow hp] at hv
  unfold e at hv
  simp at hv
  have hv0:v p R=0:=by omega
  have hC:p.Coprime R:=(hp.coprime_iff_not_dvd).mpr (by
    intro h
    have hh:=hp.factorization_pos_of_dvd hR.ne' h
    change 0<v p R at hh
    omega)
  exact ⟨R,hR,hC,hEq.symm⟩

theorem legal_step {n m Z k p d:ℕ} (hn:0<n)
    (h:RevisitCanonicalWalk.Walk true n m Z k) (hL:Legal m Z p d):
    RevisitCanonicalWalk.Walk true n (m*p^d) (next m Z p d) (k+1):=by
  obtain ⟨hp,hd,hDiv,hPay⟩:=hL
  have hm:0<m:=(RevisitPaidWalk.invariants hn (RevisitCanonicalWalk.to_paid hn h)).1
  obtain ⟨R,hR,hC,hEq⟩:=factor_split hm hp
  have hPow:p^d∣Z:=(dvd_mul_right _ _).trans hPay
  have hLedger:=RevisitGeometricRewrite.successor_ledger hp hd hDiv hPay
  have hE:Z*G p (v p m+d+1)=next m Z p d*p^d*G p (v p m+1):=by
    simpa [next,D,add_assoc,add_comm,add_left_comm] using hLedger
  exact RevisitCanonicalWalk.Walk.step h hp hd hR hC hEq hPow hE (fun _=>hDiv)

theorem solve_sound_from {n:ℕ} (hn:0<n) (f:ℕ):
    ∀{m Z k:ℕ},RevisitCanonicalWalk.Walk true n m Z k→
      solveFrom n f m Z=true→
      ∃M W j:ℕ,RevisitCanonicalWalk.Walk true n M W j∧n.Coprime W:=by
  induction f with
  | zero=>
    intro m Z k h hSol
    have hC:n.Coprime Z:=by simpa [solveFrom] using hSol
    exact ⟨m,Z,k,h,hC⟩
  | succ f ih=>
    intro m Z k h hSol
    by_cases hC:n.Coprime Z
    · exact ⟨m,Z,k,h,hC⟩
    · simp only [solveFrom,if_neg hC,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hSol
      obtain ⟨p,hp,d,hd,hL,hRest⟩:=hSol
      exact ih (legal_step hn h hL) hRest

theorem solve_sound {n:ℕ} (hn:0<n) (h:solve n=true):
    ∃m:ℕ,0<m∧Den m=n:=by
  obtain ⟨M,W,j,hPath,hC⟩:=solve_sound_from hn (4*n^2-n) (RevisitCanonicalWalk.Walk.start) h
  have hPaid:=RevisitCanonicalWalk.to_paid hn hPath
  exact ⟨M,(RevisitPaidWalk.invariants hn hPaid).1,RevisitPaidWalk.sound hn hPaid hC⟩

/-- Every canonical step can be replayed by the bounded Boolean search. -/
theorem replay_step {n m Z W p e d R f:ℕ} (hp:p.Prime) (hd:0<d) (hR:0<R)
    (hC:p.Coprime R) (hm:m=p^e*R) (hZ:0<Z)
    (hPay:p^d∣Z) (hEq:Z*G p (e+d+1)=W*p^d*G p (e+1))
    (hDiv:d∣e+1) (hRest:solveFrom n f (m*p^d) W=true):
    solveFrom n (f+1) m Z=true:=by
  by_cases hA:n.Coprime Z
  · rw [solveFrom,if_pos hA]
  have hv:v p m=e:=by
    have hz:v p R=0:=factorization_coprime_zero hp hC
    rw [hm,v_mul (pow_pos hp.pos _) hR,v_qpow hp,hz]
    simp
  have hLeg:p^d*G p (e+1)∣Z*G p (e+1+d):=by
    rw [show e+1+d=e+d+1 by omega,hEq]
    exact ⟨W,by ring⟩
  have hD:p^d*(G p (e+1)/G p d)∣Z:=
    (RevisitGeometricRewrite.rewrite_iff hp hd hDiv).mp hLeg
  have hL:Legal m Z p d:=by unfold Legal D;rw [hv];exact ⟨hp,hd,hDiv,hD⟩
  have hN:=RevisitGeometricRewrite.successor_ledger hp hd hDiv hD
  change Z*G p (e+1+d)=(Z+Z/(p^d*(G p (e+1)/G p d)))*p^d*G p (e+1) at hN
  rw [show e+1+d=e+d+1 by omega] at hN
  have hG:0<p^d*G p (e+1):=Nat.mul_pos (pow_pos hp.pos _) (Gpos _ _ (by omega))
  have hW:W=next m Z p d:=by
    unfold next D
    rw [hv]
    apply Nat.eq_of_mul_eq_mul_right hG
    simpa [mul_assoc] using hEq.symm.trans hN
  have hpZ:p≤Z:=Nat.le_of_dvd hZ ((dvd_pow_self p hd.ne').trans hPay)
  have hdZ:d≤Z:=((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hp.two_le _)).trans (Nat.le_of_dvd hZ hPay)
  simp only [solveFrom,if_neg hA,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨p,List.mem_range.mpr (by omega),d,List.mem_range.mpr (by omega),hL,hW ▸ hRest⟩

theorem replay {n m Z k:ℕ} (hn:0<n) (h:RevisitCanonicalWalk.Walk true n m Z k):
    ∀f:ℕ,k≤f→solveFrom n (f-k) m Z=true→solveFrom n f 1 n=true:=by
  induction h with
  | start=>intro f hf hSol;simpa using hSol
  | @step m Z k p e d R W h hp hd hR hC hm hPay hEq hDiv ih =>
    intro f hf hSol
    have hZ:0<Z:=(RevisitPaidWalk.invariants hn (RevisitCanonicalWalk.to_paid hn h)).2.1
    have hDiff:f-k=(f-(k+1))+1:=by omega
    apply ih f (by omega)
    rw [hDiff]
    exact replay_step hp hd hR hC hm hZ hPay hEq (hDiv rfl) hSol

theorem solve_iff {n:ℕ} (hn:0<n):
    solve n=true↔∃m Z k:ℕ,RevisitCanonicalWalk.Walk false n m Z k∧n.Coprime Z:=by
  constructor
  · intro h
    obtain ⟨M,W,j,hPath,hC⟩:=solve_sound_from hn (4*n^2-n) (RevisitCanonicalWalk.Walk.start) h
    exact (RevisitCanonicalWalk.accepting_iff hn).mpr ⟨M,W,j,hPath,hC⟩
  · intro h
    obtain ⟨m,Z,k,hPath,hC⟩:=(RevisitCanonicalWalk.accepting_iff hn).mp h
    have hk:k≤4*n^2-n:=(RevisitPaidWalk.bounds hn (RevisitCanonicalWalk.to_paid hn hPath)).2.1
    apply replay hn hPath _ hk
    cases 4*n^2-n-k with
    | zero=>exact decide_eq_true_eq.mpr hC
    | succ f=>rw [solveFrom,if_pos hC]

#print axioms solve_sound
#print axioms solve_iff
end RevisitDecision
