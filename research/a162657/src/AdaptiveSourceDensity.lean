import AdaptiveLargerSource
namespace AdaptiveSourceDensity
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 8000000

/-- Every desired number of independent odd prime factors has a
squarefree modulus whose divisor count is exactly exponential. -/
theorem squarefree_modulus (m:ℕ):
    ∃M:ℕ,0<M∧Odd M∧Squarefree M∧M.divisors.card=2^m:=by
  induction m with
  | zero=>exact ⟨1,by decide,by decide,by simp,by simp⟩
  | succ m ih=>
    obtain ⟨M,hM,hO,hSq,hCard⟩:=ih
    obtain ⟨r,hrM,hr⟩:=Nat.exists_infinite_primes (M+3)
    have hC:M.Coprime r:= (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM (by omega))).symm
    have hR:r.divisors.card=2:=by rw [hr.divisors];simp [hr.ne_one.symm]
    refine ⟨M*r,Nat.mul_pos hM hr.pos,hO.mul (hr.odd_of_ne_two (by omega)),(Nat.squarefree_mul hC).mpr ⟨hSq,hr.squarefree⟩,?_⟩
    rw [hC.card_divisors_mul,hCard,hR,pow_succ]

/-- Any odd squarefree divisor with enough independent factors pays
the adaptive low-credit larger-source reserve. -/
theorem modulus_strip {p q b T K M m:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hb:0<b) (hT:0<T) (hP:p∣G 2 T) (hQ:q∣G 2 T) (hK:T*p-1≤K)
    (hM:0<M) (hMO:Odd M) (hMS:Squarefree M) (hMC:M.divisors.card=2^m)
    (hCount:2*(T*q^K*p)+1≤2^m) (hMD:M∣b+v q (G 2 T)+K+1):
    ∀a:ℕ,0<a→∃n:ℕ,0<n∧Den n=p^a*q^b:=by
  classical
  let I:=M.divisors.erase 1
  have hIcard:2*(T*q^K*p)≤I.card:=by
    unfold I
    rw [Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr hM.ne'),hMC]
    omega
  apply AdaptiveLargerSource.squarefree_source_strip hp hq hpq hp3 hb hT hP hQ hK I hIcard
  intro d hd
  obtain ⟨hd1,hdM⟩:=Finset.mem_erase.mp hd
  have hdD:d∣M:=(Nat.mem_divisors.mp hdM).1
  have hd0:0<d:=Nat.pos_of_dvd_of_pos hdD hM
  have hdO:Odd d:=by
    apply Nat.odd_iff.mpr
    have hMO':M%2=1:=Nat.odd_iff.mp hMO
    by_contra h
    have hD:2∣d:=Nat.dvd_of_mod_eq_zero (by omega)
    have hh:=Nat.mod_eq_zero_of_dvd (hD.trans hdD)
    omega
  exact ⟨by omega,hdO,hMS.squarefree_of_dvd hdD,hdD.trans hMD⟩

/-- Every odd prime pair has a nonempty odd-modulus progression of
larger exponents with ALL smaller exponents, obtained constructively
from a squarefree stock; the modulus may be astronomically large. -/
theorem exists_progression {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p):
    ∃M k:ℕ,0<M∧Odd M∧Squarefree M∧∀a b:ℕ,0<a→0<b→M∣b+k+1→
      ∃n:ℕ,0<n∧Den n=p^a*q^b:=by
  let T:ℕ:=(p-1)*(q-1)
  have hT:0<T:=Nat.mul_pos (by omega) (by omega)
  have hFermatP:=natural_fermat hp (by decide :0<2)
    (fun h=>(not_le_of_gt (by omega :2<p)) (Nat.le_of_dvd (by decide :0<2) h))
  have hEqP:=G_sub_one 2 (p-1) (by decide)
  simp only [Nat.reduceSubDiff,one_mul] at hEqP
  have hpD:p∣G 2 (p-1):=by simpa [hEqP] using hFermatP
  have hFermatQ:=natural_fermat hq (by decide :0<2)
    (fun h=>(not_le_of_gt (by omega :2<q)) (Nat.le_of_dvd (by decide :0<2) h))
  have hEqQ:=G_sub_one 2 (q-1) (by decide)
  simp only [Nat.reduceSubDiff,one_mul] at hEqQ
  have hqD:q∣G 2 (q-1):=by simpa [hEqQ] using hFermatQ
  have hP:p∣G 2 T:=period_funding hpD
  have hQ:q∣G 2 T:=by unfold T;rw [mul_comm];exact period_funding hqD
  let K:=T*p-1
  let m:=2*(T*q^K*p)+1
  obtain ⟨M,hM,hMO,hMS,hMC⟩:=squarefree_modulus m
  have hCount:2*(T*q^K*p)+1≤2^m:=by have hh:=m.lt_two_pow_self;omega
  refine ⟨M,v q (G 2 T)+K,hM,hMO,hMS,?_⟩
  intro a b ha hb hMD
  exact modulus_strip hp hq hpq hp3 hb hT hP hQ le_rfl hM hMO hMS hMC hCount
    (by simpa [Nat.add_assoc] using hMD) a ha
#print axioms squarefree_modulus
#print axioms modulus_strip
#print axioms exists_progression
end AdaptiveSourceDensity
