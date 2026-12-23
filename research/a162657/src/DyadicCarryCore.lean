import LinearCompanionBound
namespace DyadicCarryCore
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin DenominatorGrid Finset
set_option maxHeartbeats 8000000
/-- For any base congruent to 1 mod 4, the two-adic charge of a
geometric sum is exactly that of its length. Elementary factorization
proof, not a special-case computational theorem. -/
theorem two_adic_geom {x k : ℕ} (hX : x%4=1) (hk : 0<k) : v 2 (G x k)=v 2 k := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hOdd : Odd k
    · have hxm : x%2=1 := by omega
      have hkm:=Nat.odd_iff.mp hOdd
      have hG : ¬2∣G x k := by intro h;have h0:=Nat.mod_eq_zero_of_dvd h;rw [G_mod_one (by decide) hxm,hkm] at h0;omega
      have hk2 : ¬2∣k := by omega
      exact (Nat.factorization_eq_zero_of_not_dvd hG).trans (Nat.factorization_eq_zero_of_not_dvd hk2).symm
    · have he : 2∣k := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hOdd)
      obtain ⟨m,hm⟩:=he
      have hm0 : 0<m := by omega
      have hmlt : m<k := by omega
      have hx2 : x^2%4=1 := by rw [Nat.pow_mod,hX]
      have hG2 : G x 2=x+1 := by simp [G,Finset.sum_range_succ,add_comm]
      have hV : v 2 (x+1)=1 := by
        have h2 : 2∣x+1 := by omega
        have hLow := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero x)).mp h2
        change 1≤v 2 (x+1) at hLow
        by_contra! h
        have hDiv := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero x)).mpr (show 2≤(x+1).factorization 2 by change 2≤v 2 (x+1);omega)
        omega
      rw [hm,G_times,v_mul (Gpos _ _ (by decide)) (Gpos _ _ hm0),hG2,hV,
          ih m hmlt hx2 hm0,v_mul (by decide : 0<2) hm0,show v 2 2=1 from Nat.prime_two.factorization_self]

/-- Exact two-adic growth after a return congruent to 1 mod 4. -/
theorem exact_active_two {q T k : ℕ} (hT : 0<T) (hk : 0<k) (hOne : q^T%4=1) :
    v 2 (G q (T*k))=v 2 (G q T)+v 2 k := by
  rw [G_times,v_mul (Gpos _ _ hT) (Gpos _ _ hk),two_adic_geom hOne hk]

theorem gate {q:ℕ} (hq:Odd q):∀ L,2∣G q L↔2∣L:=by
  intro L
  have hq2:=Nat.odd_iff.mp hq
  rw [Nat.dvd_iff_mod_eq_zero,G_mod_one (by decide) hq2,Nat.dvd_iff_mod_eq_zero]
theorem active {q L:ℕ} (hq:Odd q) (hL:0<L) (he:2∣L):
    v 2 (G q L)=v 2 (G q 2)+v 2 (L/2):=by
  have hq2:=Nat.odd_iff.mp hq
  have hQfour:q%4=1∨q%4=3:=by omega
  have hQsq:q^2%4=1:=by rcases hQfour with h|h <;> rw [Nat.pow_mod,h]
  obtain ⟨t,ht⟩:=he
  have ht0:0<t:=by omega
  rw [ht,exact_active_two (by decide) ht0 hQsq,Nat.mul_div_cancel_left t (by decide)]
theorem bound {q L:ℕ} (hq:Odd q) (hL:0<L):
    v 2 (G q L)≤v 2 (G q 2)+v 2 L:=by
  by_cases h:2∣L
  · rw [active hq hL h]
    obtain ⟨t,ht⟩:=h
    have ht0:0<t:=by omega
    rw [ht,Nat.mul_div_cancel_left t (by decide),v_mul (by decide : 0<2) ht0]
    omega
  · have hz:v 2 (G q L)=0:=Nat.factorization_eq_zero_of_not_dvd (fun hd=>h ((gate hq L).mp hd))
    rw [hz]
    exact Nat.zero_le _
#print axioms bound
end DyadicCarryCore
