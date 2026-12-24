import RevisitDecision
namespace RevisitAliveCounterexamples
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset RevisitDecision
set_option maxHeartbeats 6000000

def Alive (n m Z:ℕ):Prop:=∀p∈n.primeFactors,p∣Z→Legal m Z p 1
def Relaxed (n m Z:ℕ):Prop:=∀p∈n.primeFactors,p∣Z→∃d:ℕ,Legal m Z p d

theorem paid_pow {m Z p d:ℕ} (h:Legal m Z p d):p^d∣Z:=(dvd_mul_right _ _).trans h.2.2.2
theorem paid_prime {m Z p d:ℕ} (h:Legal m Z p d):p∣Z:=(dvd_pow_self _ h.2.1.ne').trans (paid_pow h)

theorem prime_six {p:ℕ} (hp:p.Prime) (hd:p∣6):p=2∨p=3:=by
  rw [show (6:ℕ)=2*3 by decide] at hd
  rcases hp.dvd_mul.mp hd with h|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : (3:ℕ).Prime)).mp h)

theorem v2_1:v 2 1=0:=by simp [v]
theorem v3_2:v 3 2=0:=Nat.factorization_eq_zero_of_not_dvd (by decide)
theorem v7_12:v 7 12=0:=Nat.factorization_eq_zero_of_not_dvd (by decide)
theorem v2_6:v 2 6=1:=by
  rw [show (6:ℕ)=2*3 by decide,v_mul (by decide:0<2) (by decide:0<3),show v 2 2=1 from Nat.prime_two.factorization_self,show v 2 3=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
theorem v2_12:v 2 12=2:=by
  rw [show (12:ℕ)=2^2*3 by decide,v_mul (by decide:0<2^2) (by decide:0<3),v_qpow Nat.prime_two,show v 2 3=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
  simp
theorem v3_24:v 3 24=1:=by
  rw [show (24:ℕ)=8*3 by decide,v_mul (by decide:0<8) (by decide:0<3),show v 3 8=0 from Nat.factorization_eq_zero_of_not_dvd (by decide),show v 3 3=1 from (by decide : (3:ℕ).Prime).factorization_self]
theorem v2_84:v 2 84=2:=by
  rw [show (84:ℕ)=2^2*21 by decide,v_mul (by decide:0<2^2) (by decide:0<21),v_qpow Nat.prime_two,show v 2 21=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
  simp
theorem v2_672:v 2 672=5:=by
  rw [show (672:ℕ)=2^5*21 by decide,v_mul (by decide:0<2^5) (by decide:0<21),v_qpow Nat.prime_two,show v 2 21=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
  simp

theorem L1:Legal 1 6 2 1:=by rw [Legal,D,v2_1];decide
theorem L2:Legal 2 9 3 1:=by rw [Legal,D,v3_2];decide
theorem L3:Legal 6 12 2 1:=by rw [Legal,D,v2_6];decide
theorem L4:Legal 12 14 2 1:=by rw [Legal,D,v2_12];decide
theorem L5:Legal 12 14 7 1:=by rw [Legal,D,v7_12];decide
theorem L6:Legal 84 16 2 3:=by rw [Legal,D,v2_84];decide
theorem noL1:¬Legal 24 15 3 1:=by rw [Legal,D,v3_24];decide
theorem noL2:¬Legal 84 16 2 1:=by rw [Legal,D,v2_84];decide
theorem noL3:¬Legal 672 18 2 1:=by rw [Legal,D,v2_672];decide
theorem N1:next 1 6 2 1=9:=by rw [next,D,v2_1];decide
theorem N2:next 2 9 3 1=12:=by rw [next,D,v3_2];decide
theorem N3:next 6 12 2 1=14:=by rw [next,D,v2_6];decide
theorem N4:next 12 14 2 1=15:=by rw [next,D,v2_12];decide
theorem N5:next 12 14 7 1=16:=by rw [next,D,v7_12];decide
theorem N6:next 84 16 2 3=18:=by rw [next,D,v2_84];decide
theorem mem2:2∈(6:ℕ).primeFactors:=Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by decide,by decide⟩
theorem mem3:3∈(6:ℕ).primeFactors:=Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩

theorem reach_m12:RevisitCanonicalWalk.Walk true 6 12 14 3:=by
  have h0:RevisitCanonicalWalk.Walk true 6 1 6 0:=RevisitCanonicalWalk.Walk.start
  have h1:=legal_step (by decide:0<(6:ℕ)) h0 L1
  rw [N1] at h1
  change RevisitCanonicalWalk.Walk true 6 2 9 1 at h1
  have h2:=legal_step (by decide:0<(6:ℕ)) h1 L2
  rw [N2] at h2
  change RevisitCanonicalWalk.Walk true 6 6 12 2 at h2
  have h3:=legal_step (by decide:0<(6:ℕ)) h2 L3
  rw [N3] at h3
  change RevisitCanonicalWalk.Walk true 6 12 14 3 at h3
  exact h3

theorem alive_m12:Alive 6 12 14:=by
  intro p hp hd
  obtain ⟨hP,hD,_⟩:=Nat.mem_primeFactors.mp hp
  rcases prime_six hP hD with h|h
  · subst p;exact L4
  · subst p;exact False.elim ((by decide:¬3∣14) hd)

/-- Refutes the proposed universal safe-unit-reservation lemma.
Both legal successors violate aliveness, although other paths win. -/
theorem no_safe_unit {p d:ℕ} (h:Legal 12 14 p d):
    ¬Alive 6 (12*p^d) (next 12 14 p d):=by
  have hp:=h.1
  have hP:=paid_prime h
  rw [show (14:ℕ)=2*7 by decide] at hP
  rcases hp.dvd_mul.mp hP with h2|h7
  · have he:p=2:=(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst p
    have hd:d=1:=by
      by_contra! hn
      have hh:2^2∣14:=(pow_dvd_pow 2 (by have h0:=h.2.1;omega:2≤d)).trans (paid_pow h)
      exact (by decide:¬(2:ℕ)^2∣14) hh
    subst d
    rw [N4]
    change ¬Alive 6 24 15
    intro hA
    exact noL1 (hA 3 mem3 (by decide))
  · have he:p=7:=(Nat.prime_dvd_prime_iff_eq hp (by decide : (7:ℕ).Prime)).mp h7
    subst p
    have hd:d=1:=by
      by_contra! hn
      have hh:7^2∣14:=(pow_dvd_pow 7 (by have h0:=h.2.1;omega:2≤d)).trans (paid_pow h)
      exact (by decide:¬(7:ℕ)^2∣14) hh
    subst d
    rw [N5]
    change ¬Alive 6 84 16
    intro hA
    exact noL2 (hA 2 mem2 (by decide))

theorem reach_m84:RevisitCanonicalWalk.Walk true 6 84 16 4:=by
  have h:=legal_step (by decide:0<(6:ℕ)) reach_m12 L5
  rw [N5] at h
  change RevisitCanonicalWalk.Walk true 6 84 16 4 at h
  exact h

theorem relaxed_m84:Relaxed 6 84 16:=by
  intro p hp hd
  obtain ⟨hP,hD,_⟩:=Nat.mem_primeFactors.mp hp
  rcases prime_six hP hD with h|h
  · subst p;exact ⟨3,L6⟩
  · subst p;exact False.elim ((by decide:¬3∣16) hd)

/-- Even "every unfinished prime has some legal move" is not
preservable. The only move from this reachable relaxed state
locks target 2, although target 3 can later move. -/
theorem no_safe_relaxed {p d:ℕ} (h:Legal 84 16 p d):
    ¬Relaxed 6 (84*p^d) (next 84 16 p d):=by
  have hP:=paid_prime h
  rw [show (16:ℕ)=2^4 by decide] at hP
  have he:p=2:=(Nat.prime_dvd_prime_iff_eq h.1 Nat.prime_two).mp (h.1.dvd_of_dvd_pow hP)
  subst p
  have hDiv:d∣3:=by have hh:=h.2.2.1;rw [v2_84] at hh;exact hh
  have hLe:d≤3:=Nat.le_of_dvd (by decide) hDiv
  have hd:d=3:=by
    interval_cases d
    · exact False.elim (by have hh:=h.2.1;omega)
    · exact False.elim (noL2 h)
    · exact False.elim ((by decide:¬(2:ℕ)∣3) hDiv)
    · rfl
  subst d
  rw [N6]
  change ¬Relaxed 6 672 18
  intro hA
  obtain ⟨j,hJ⟩:=hA 2 mem2 (by decide)
  have hj:j=1:=by
    by_contra! hn
    have hh:2^2∣18:=(pow_dvd_pow 2 (by have h0:=hJ.2.1;omega:2≤j)).trans (paid_pow hJ)
    exact (by decide:¬(2:ℕ)^2∣18) hh
  subst j
  exact noL3 hJ

#print axioms no_safe_unit
#print axioms no_safe_relaxed
end RevisitAliveCounterexamples
