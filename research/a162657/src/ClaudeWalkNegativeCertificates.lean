import PaidWalkPruning
namespace ClaudeWalkNegativeCertificates
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid PaidWalkPruning
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
theorem pr_2:(2:ℕ).Prime:=by decide
theorem pr_3:(3:ℕ).Prime:=by decide
theorem pr_5:(5:ℕ).Prime:=by decide
theorem pr_7:(7:ℕ).Prime:=by decide
theorem pr_31:(31:ℕ).Prime:=by decide
theorem pr_127:(127:ℕ).Prime:=by decide
theorem val_cert {p n w : ℕ} (hp:p.Prime) (hn:n≠0) (hd:p^w∣n) (hN:¬p^(w+1)∣n):v p n=w:=by
  have hL:w≤v p n:=(hp.pow_dvd_iff_le_factorization hn).mp hd
  have hH:¬w+1≤v p n:=fun h=>hN ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega
theorem n96_z280_u2_3:¬Accepts 96 {2,3} 280 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n96_z216_u2_7:¬Accepts 96 {2,7} 216 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n96_z189_u2:¬Accepts 96 {2} 189:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(96:ℕ).Coprime 189) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(3^3)*(7^1):=by rw [show (1:ℕ)*(3^3)*(7^1)=189 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=3:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=280:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^3) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 ({2}:Finset ℕ)={2,3}:=by decide
      rw [hU] at hTail
      exact n96_z280_u2_3 hTail
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(7:ℕ)^2∣189) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=216:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 7 ({2}:Finset ℕ)={2,7}:=by decide
        rw [hU] at hTail
        exact n96_z216_u2_7 hTail
theorem n96_z255_u2_3:¬Accepts 96 {2,3} 255 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n96_z128_u3:¬Accepts 96 {3} 128:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(96:ℕ).Coprime 128) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^7):=by rw [show (1:ℕ)*(2^7)=128 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with (h|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=7:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=255:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^7) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 ({3}:Finset ℕ)={2,3}:=by decide
      rw [hU] at hTail
      exact n96_z255_u2_3 hTail
theorem n96_z96_u:¬Accepts 96 ∅ 96:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(96:ℕ).Coprime 96) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^5)*(3^1):=by rw [show (1:ℕ)*(2^5)*(3^1)=96 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=5:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=189:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^5) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 (∅:Finset ℕ)={2}:=by decide
      rw [hU] at hTail
      exact n96_z189_u2 hTail
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=128:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 (∅:Finset ℕ)={3}:=by decide
      rw [hU] at hTail
      exact n96_z128_u3 hTail
theorem no_paid_walk_96:¬Accepts 96 ∅ 96:=n96_z96_u
#print axioms no_paid_walk_96
theorem n108_z280_u2_3:¬Accepts 108 {2,3} 280 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n108_z216_u2_7:¬Accepts 108 {2,7} 216 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n108_z189_u2:¬Accepts 108 {2} 189:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(108:ℕ).Coprime 189) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(3^3)*(7^1):=by rw [show (1:ℕ)*(3^3)*(7^1)=189 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=3:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=280:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^3) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 ({2}:Finset ℕ)={2,3}:=by decide
      rw [hU] at hTail
      exact n108_z280_u2_3 hTail
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(7:ℕ)^2∣189) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=216:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 7 ({2}:Finset ℕ)={2,7}:=by decide
        rw [hU] at hTail
        exact n108_z216_u2_7 hTail
theorem n108_z315_u2_3:¬Accepts 108 {2,3} 315 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n108_z192_u3_5:¬Accepts 108 {3,5} 192 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n108_z160_u3:¬Accepts 108 {3} 160:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(108:ℕ).Coprime 160) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^5)*(5^1):=by rw [show (1:ℕ)*(2^5)*(5^1)=160 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=5:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=315:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^5) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 ({3}:Finset ℕ)={2,3}:=by decide
      rw [hU] at hTail
      exact n108_z315_u2_3 hTail
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(5:ℕ)^2∣160) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=192:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 5 ({3}:Finset ℕ)={3,5}:=by decide
        rw [hU] at hTail
        exact n108_z192_u3_5 hTail
theorem n108_z108_u:¬Accepts 108 ∅ 108:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(108:ℕ).Coprime 108) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^2)*(3^3):=by rw [show (1:ℕ)*(2^2)*(3^3)=108 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=2:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=189:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^2) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 (∅:Finset ℕ)={2}:=by decide
      rw [hU] at hTail
      exact n108_z189_u2 hTail
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=3:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=160:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^3) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 (∅:Finset ℕ)={3}:=by decide
      rw [hU] at hTail
      exact n108_z160_u3 hTail
theorem no_paid_walk_108:¬Accepts 108 ∅ 108:=n108_z108_u
#print axioms no_paid_walk_108
theorem n432_z1240_u2_3:¬Accepts 432 {2,3} 1240 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n432_z864_u2_31:¬Accepts 432 {2,31} 864 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n432_z837_u2:¬Accepts 432 {2} 837:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(432:ℕ).Coprime 837) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(3^3)*(31^1):=by rw [show (1:ℕ)*(3^3)*(31^1)=837 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=3:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=1240:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^3) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 ({2}:Finset ℕ)={2,3}:=by decide
      rw [hU] at hTail
      exact n432_z1240_u2_3 hTail
    · have hR:r=31:=(Nat.prime_dvd_prime_iff_eq hr pr_31).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(31:ℕ)^2∣837) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=864:=Nat.eq_of_mul_eq_mul_right (by decide :0<(31:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 31 ({2}:Finset ℕ)={2,31}:=by decide
        rw [hU] at hTail
        exact n432_z864_u2_31 hTail
theorem n432_z1275_u2_3:¬Accepts 432 {2,3} 1275 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n432_z768_u3_5:¬Accepts 432 {3,5} 768 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n432_z640_u3:¬Accepts 432 {3} 640:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(432:ℕ).Coprime 640) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^7)*(5^1):=by rw [show (1:ℕ)*(2^7)*(5^1)=640 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=7:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=1275:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^7) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 ({3}:Finset ℕ)={2,3}:=by decide
      rw [hU] at hTail
      exact n432_z1275_u2_3 hTail
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(5:ℕ)^2∣640) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=768:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 5 ({3}:Finset ℕ)={3,5}:=by decide
        rw [hU] at hTail
        exact n432_z768_u3_5 hTail
theorem n432_z432_u:¬Accepts 432 ∅ 432:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(432:ℕ).Coprime 432) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^4)*(3^3):=by rw [show (1:ℕ)*(2^4)*(3^3)=432 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=4:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=837:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^4) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 (∅:Finset ℕ)={2}:=by decide
      rw [hU] at hTail
      exact n432_z837_u2 hTail
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=3:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=640:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^3) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 (∅:Finset ℕ)={3}:=by decide
      rw [hU] at hTail
      exact n432_z640_u3 hTail
theorem no_paid_walk_432:¬Accepts 432 ∅ 432:=n432_z432_u
#print axioms no_paid_walk_432
theorem n1728_z5080_u2_3:¬Accepts 1728 {2,3} 5080 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n1728_z3456_u2_127:¬Accepts 1728 {2,127} 3456 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n1728_z3429_u2:¬Accepts 1728 {2} 3429:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(1728:ℕ).Coprime 3429) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(3^3)*(127^1):=by rw [show (1:ℕ)*(3^3)*(127^1)=3429 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=3:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=5080:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^3) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 ({2}:Finset ℕ)={2,3}:=by decide
      rw [hU] at hTail
      exact n1728_z5080_u2_3 hTail
    · have hR:r=127:=(Nat.prime_dvd_prime_iff_eq hr pr_127).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(127:ℕ)^2∣3429) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=3456:=Nat.eq_of_mul_eq_mul_right (by decide :0<(127:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 127 ({2}:Finset ℕ)={2,127}:=by decide
        rw [hU] at hTail
        exact n1728_z3456_u2_127 hTail
theorem n1728_z5115_u2_3:¬Accepts 1728 {2,3} 5115 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n1728_z3072_u3_5:¬Accepts 1728 {3,5} 3072 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n1728_z2560_u3:¬Accepts 1728 {3} 2560:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(1728:ℕ).Coprime 2560) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^9)*(5^1):=by rw [show (1:ℕ)*(2^9)*(5^1)=2560 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=9:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=5115:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^9) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 ({3}:Finset ℕ)={2,3}:=by decide
      rw [hU] at hTail
      exact n1728_z5115_u2_3 hTail
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(5:ℕ)^2∣2560) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=3072:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 5 ({3}:Finset ℕ)={3,5}:=by decide
        rw [hU] at hTail
        exact n1728_z3072_u3_5 hTail
theorem n1728_z1728_u:¬Accepts 1728 ∅ 1728:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(1728:ℕ).Coprime 1728) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^6)*(3^3):=by rw [show (1:ℕ)*(2^6)*(3^3)=1728 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=6:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=3429:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^6) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 (∅:Finset ℕ)={2}:=by decide
      rw [hU] at hTail
      exact n1728_z3429_u2 hTail
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=3:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=2560:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^3) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 (∅:Finset ℕ)={3}:=by decide
      rw [hU] at hTail
      exact n1728_z2560_u3 hTail
theorem no_paid_walk_1728:¬Accepts 1728 ∅ 1728:=n1728_z1728_u
#print axioms no_paid_walk_1728
end ClaudeWalkNegativeCertificates
