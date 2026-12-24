import RevisitPerfectCapacity
namespace RevisitPairMinimum
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 12000000

def Accepted (n:ℕ):Prop:=∃M W:ℕ,Reach n M W∧n.Coprime W

theorem prime_power (p a:ℕ) (hp:p.Prime):Accepted (p^a):=by
  have hZ:0<p^a:=pow_pos hp.pos _
  have hEq:p^a*G p (0+a+1)=G p (a+1)*p^a*G p (0+1):=by simp [zero_add,G];ring
  have hPath:=RevisitMinimalDecomposition.decompose hp a hZ (dvd_refl _) hEq
  have h0:Reach (p^a) (p^0*1) (p^a):=by simpa using (Reach.start (n:=p^a))
  have hR:=RevisitOneDefectOptimum.forward_path hp hPath (R:=1) (by decide) (by simp) h0
  have hC:p.Coprime (G p (a+1)):=(hp.coprime_iff_not_dvd).mpr (own_not_dvd hp.one_lt (by omega))
  exact ⟨p^a,G p (a+1),by simpa using hR,hC.pow_left _⟩

def PairCore (n p q:ℕ):Prop:=
    ∃M W r t g:ℕ,Reach n M W∧((r=p∧t=q)∨(r=q∧t=p))∧
      v t W=0∧0<v r W∧1<g∧g∣v r M+1∧¬g∣v r W∧v r W<2*g∧
      (∀j:ℕ,G r (v r M+1)∣W*G r j↔g∣j)∧
      (∀m Z:ℕ,Reach n m Z→OneClear r t Z→Z≤W)

/-- Only the single predecessor n/p is needed to derive the
maximum one-defect core, not the full universal minimality
assumption. -/
theorem pair_core_from_pred {p q a b:ℕ} (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (ha:0<a) (hb:0<b) (hPred:Accepted (p^(a-1)*q^b))
    (hFail:¬Accepted (p^a*q^b)):PairCore (p^a*q^b) p q:=by
  let n:=p^a*q^b
  let N:=p^(a-1)*q^b
  have hn:0<n:=Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hN:0<N:=Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hForm:n=p*N:=by
    have hPow:p^a=p^(a-1)*p:=by rw [←pow_succ];congr 1;omega
    unfold n N
    rw [hPow];ring
  obtain ⟨M0,Z0,hR0,hC0⟩:=hPred
  have hR:Reach n M0 (p*Z0):=hForm.symm ▸ RevisitReversibleInduction.scale hR0 p
  have hQ:q∣N:=(dvd_pow_self _ hb.ne').trans (dvd_mul_left _ _)
  have hNo:¬q∣Z0:=(hq.coprime_iff_not_dvd).mp (hC0.of_dvd_left hQ)
  have hNoZ:¬q∣p*Z0:=by
    intro hd
    rcases hq.dvd_mul.mp hd with h|h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
    · exact hNo h
  have hClear:OneClear p q (p*Z0):=Or.inr (Nat.factorization_eq_zero_of_not_dvd hNoZ)
  have hNoBoth:∀M Z:ℕ,Reach n M Z→¬(v p Z=0∧v q Z=0):=by
    intro M Z hR hB
    have hZ:0<Z:=(invariant hn hR).2.1
    have hP:p.Coprime Z:=(hp.coprime_iff_not_dvd).mpr (by
      intro h;have hh:=hp.factorization_pos_of_dvd hZ.ne' h;change 0<v p Z at hh;omega)
    have hQ':q.Coprime Z:=(hq.coprime_iff_not_dvd).mpr (by
      intro h;have hh:=hq.factorization_pos_of_dvd hZ.ne' h;change 0<v q Z at hh;omega)
    exact hFail ⟨M,Z,hR,(hP.pow_left _).mul_left (hQ'.pow_left _)⟩
  exact pair_failure_witness hn hp hq hne hR hClear hNoBoth

/-- If the reversible path conjecture fails for ANY fixed pair
of primes, there is a failure core for a least target within
that pair. No assumption about other primes or higher rank
targets is needed. -/
theorem minimal_for_pair {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (hFail:∃a b:ℕ,0<a∧0<b∧¬Accepted (p^a*q^b)):
    ∃a b:ℕ,0<a∧0<b∧¬Accepted (p^a*q^b)∧PairCore (p^a*q^b) p q:=by
  classical
  let P (N:ℕ):Prop:=∃a b:ℕ,0<a∧0<b∧N=p^a*q^b∧¬Accepted N
  obtain ⟨a,b,ha,hb,hNo⟩:=hFail
  have hEx:∃N,P N:=⟨p^a*q^b,a,b,ha,hb,rfl,hNo⟩
  let N:=Nat.find hEx
  obtain ⟨A,B,hA,hB,hN,hBad⟩:=Nat.find_spec hEx
  have hPred:Accepted (p^(A-1)*q^B):=by
    by_cases h:A=1
    · subst A
      simpa using prime_power q B hq
    · have hA':0<A-1:=by omega
      by_contra! hNoPred
      have hP:P (p^(A-1)*q^B):=⟨A-1,B,hA',hB,rfl,hNoPred⟩
      have hMin:=Nat.find_min' hEx hP
      have hPos:0<p^(A-1)*q^B:=Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
      have hEq:p^A*q^B=p*(p^(A-1)*q^B):=by
        have hh:p^A=p^(A-1)*p:=by rw [←pow_succ];congr 1;omega
        rw [hh];ring
      have hLt:p^(A-1)*q^B<N:=by
        change p^(A-1)*q^B<Nat.find hEx
        rw [hN,hEq];have hh:=Nat.mul_lt_mul_of_pos_right hp.one_lt hPos;simpa using hh
      omega
  have hNo':¬Accepted (p^A*q^B):=by rwa [←hN]
  exact ⟨A,B,hA,hB,hNo',pair_core_from_pred hp hq hne hA hB hPred hNo'⟩

#print axioms prime_power
#print axioms pair_core_from_pred
#print axioms minimal_for_pair
end RevisitPairMinimum
