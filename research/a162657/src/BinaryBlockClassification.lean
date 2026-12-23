import BinaryPairBound
namespace BinaryBlockClassification
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid BinaryPairBound
set_option maxHeartbeats 10000000

theorem cap_mono {F C:ℕ} (h:F≤C):cap F≤cap C:=by unfold cap;gcongr

theorem base_le_cap {F:ℕ} (hF:0<F):F≤cap F:=by
  unfold cap
  have h:F≤F^3:=Nat.le_self_pow (by decide) _
  omega

/-- Any paid block containing 2 with rank at most two either has bounded
binary power or has abundancy exactly 2. The latter is harmless and
removable from any coprime odd remainder without changing its reduced
denominator. -/
theorem classify {F H:ℕ} (hF:0<F) (hH:1<H) (h2:2∣H) (hCard:H.primeFactors.card≤2)
    (hPay:Den H∣F):2^(v 2 H)≤cap F ∨ sig H=2*H := by
  classical
  have hHp:0<H:=by omega
  have hM:2∈H.primeFactors:=Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hHp.ne'⟩
  let S:=H.primeFactors.erase 2
  have hS:S.card≤1:=by unfold S;rw [card_erase_of_mem hM];omega
  let a:=v 2 H
  have ha:0<a:=Nat.prime_two.factorization_pos_of_dvd hHp.ne' h2
  by_cases hEmpty:S=∅
  · have hSupport:H.primeFactors={2}:=by
      have hh:insert 2 S=H.primeFactors:=insert_erase hM
      rw [hEmpty] at hh
      exact hh.symm
    have hHform:H=2^a:=by
      have hh:=Nat.prod_primeFactors_pow_factorization hHp.ne'
      rw [hSupport,prod_singleton] at hh
      exact hh
    have hh:2^a∣F:=by rwa [hHform,OneCarrierDonor.den_prime_pow Nat.prime_two] at hPay
    exact Or.inl ((Nat.le_of_dvd hF hh).trans (base_le_cap hF))
  · have hCard1:S.card=1:=by have hh:0<S.card:=card_pos.mpr (nonempty_iff_ne_empty.mpr hEmpty);omega
    obtain ⟨r,hrS⟩:=card_eq_one.mp hCard1
    have hrMem:r∈S:=by rw [hrS];exact mem_singleton_self _
    have hr: r.Prime:=(Nat.mem_primeFactors.mp (mem_erase.mp hrMem).2).1
    have hr2:r≠2:=(mem_erase.mp hrMem).1
    let b:=v r H
    have hb:0<b:=hr.factorization_pos_of_dvd hHp.ne' (Nat.mem_primeFactors.mp (mem_erase.mp hrMem).2).2.1
    have hSupport:H.primeFactors={2,r}:=by
      have hh:insert 2 S=H.primeFactors:=insert_erase hM
      rw [hrS] at hh
      exact hh.symm
    have hHform:H=2^a*r^b:=by
      have hh:=Nat.prod_primeFactors_pow_factorization hHp.ne'
      rw [hSupport,prod_pair (Ne.symm hr2)] at hh
      exact hh
    rw [hHform] at hPay
    rcases binary_pair_bound hF hr hr2 ha hb hPay with hl|⟨hb1,hr1⟩
    · exact Or.inl hl
    · right
      have hC: (2^a).Coprime (r^b):=((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)).pow _ _
      rw [hHform,sigmul hC,gpow Nat.prime_two,gpow hr,hb1,pow_one]
      have hG:G 2 (a+1)=r:=by rw [hr1];simpa using G_sub_one 2 (a+1) (by decide)
      have hG2:G r 2=r+1:=by simp [G,sum_range_succ,add_comm]
      rw [show 1+1=2 by decide,hG,hG2]
      have hh:r+1=2^(a+1):=by
        rw [hr1]
        have hPos:0<2^(a+1):=by positivity
        omega
      rw [hh,pow_succ];ring

#print axioms classify
end BinaryBlockClassification
