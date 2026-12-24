import RevisitFreshTransfer
import RevisitReversibleInduction
namespace RevisitMinimalFailureCore
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 11000000

/-- If a minimal counterexample to full reversible-path
universality is a two-prime target, there is a precise
maximum-stock one-defect core: nontrivial lock, less than
two lock units but nondivisible stock, every fresh prime
is squarefree and sends credit to the other target. This
is a necessary condition, not a contradiction yet. -/
theorem minimal_pair_failure {p q a b n:ℕ} (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (ha:0<a) (hb:0<b) (hn:n=p^a*q^b)
    (hSmall:∀N:ℕ,0<N→N<n→∃M Z:ℕ,Reach N M Z∧N.Coprime Z)
    (hFail:∀M Z:ℕ,Reach n M Z→¬n.Coprime Z):
    ∃M W r t g:ℕ,Reach n M W∧((r=p∧t=q)∨(r=q∧t=p))∧
      v t W=0∧0<v r W∧1<g∧g∣v r M+1∧¬g∣v r W∧v r W<2*g∧
      (∀j:ℕ,G r (v r M+1)∣W*G r j↔g∣j)∧
      (∀ u : ℕ, u.Prime → ¬u∣M → u∣W → u≠r∧u≠t∧v u W=1∧t∣u+1)∧
      (G t (v t M+1)∣W→∀ u : ℕ, u.Prime → ¬u∣M → u∣W → u∣G t (v t M+1)):=by
  let N:=p^(a-1)*q^b
  have hN:0<N:=Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hNform:n=p*N:=by
    have hPow:p^a=p^(a-1)*p:=by rw [←pow_succ];congr 1;omega
    rw [hn,hPow];unfold N;ring
  have hLt:N<n:=by
    rw [hNform,mul_comm p N]
    have hh:=Nat.mul_lt_mul_of_pos_left hp.one_lt hN
    simpa using hh
  obtain ⟨M0,Z0,hR0,hC0⟩:=hSmall N hN hLt
  have hR:Reach n M0 (p*Z0):=hNform.symm ▸ RevisitReversibleInduction.scale hR0 p
  have hQ:q∣N:=(dvd_pow_self _ hb.ne').trans (dvd_mul_left _ _)
  have hNo:¬q∣Z0:=((hq.coprime_iff_not_dvd).mp (hC0.of_dvd_left hQ))
  have hQZ:¬q∣p*Z0:=by
    intro hd
    rcases hq.dvd_mul.mp hd with h|h
    · exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
    · exact hNo h
  have hClear:OneClear p q (p*Z0):=Or.inr (Nat.factorization_eq_zero_of_not_dvd hQZ)
  have hn0:0<n:=by rw [hn];exact Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hNoBoth:∀M Z:ℕ,Reach n M Z→¬(v p Z=0∧v q Z=0):=by
    intro M Z hR hB
    have hZ:0<Z:=(invariant hn0 hR).2.1
    have hP:p.Coprime Z:=(hp.coprime_iff_not_dvd).mpr (by
      intro h;have hh:=hp.factorization_pos_of_dvd hZ.ne' h;change 0<v p Z at hh;omega)
    have hQ':q.Coprime Z:=(hq.coprime_iff_not_dvd).mpr (by
      intro h;have hh:=hq.factorization_pos_of_dvd hZ.ne' h;change 0<v q Z at hh;omega)
    have hC:n.Coprime Z:=by rw [hn];exact (hP.pow_left _).mul_left (hQ'.pow_left _)
    exact hFail M Z hR hC
  obtain ⟨M,W,r,t,g,hReach,hPair,hT,hP,hg,hgL,hNo',hBound,hGate,hMax⟩:=
    pair_failure_witness hn0 hp hq hne hR hClear hNoBoth
  have ht:t.Prime:=by rcases hPair with ⟨_,rfl⟩|⟨_,rfl⟩;exact hq;exact hp
  refine ⟨M,W,r,t,g,hReach,hPair,hT,hP,hg,hgL,hNo',hBound,hGate,?_,?_⟩
  · intro u hu hFresh hStock
    exact RevisitFreshBarrier.fresh_barrier hn0 hReach ht hu hT hFresh hStock hMax
  · intro hFree u hu hFresh hStock
    exact RevisitFreshTransfer.fresh_must_fund_cleared_row hn0 hReach ht hu hT hFresh hStock hFree hMax

#print axioms minimal_pair_failure
end RevisitMinimalFailureCore
