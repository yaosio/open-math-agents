import PaidWalkPruning
namespace PaidWalkNegativeCertificates
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid PaidWalkPruning
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
theorem pr_2:(2:ℕ).Prime:=by decide
theorem pr_3:(3:ℕ).Prime:=by decide
theorem pr_5:(5:ℕ).Prime:=by decide
theorem pr_7:(7:ℕ).Prime:=by decide
theorem pr_13:(13:ℕ).Prime:=by decide
theorem pr_19:(19:ℕ).Prime:=by decide
theorem pr_31:(31:ℕ).Prime:=by decide
theorem pr_127:(127:ℕ).Prime:=by decide
theorem val_cert {p n w : ℕ} (hp:p.Prime) (hn:n≠0) (hd:p^w∣n) (hN:¬p^(w+1)∣n):v p n=w:=by
  have hL:w≤v p n:=(hp.pow_dvd_iff_le_factorization hn).mp hd
  have hH:¬w+1≤v p n:=fun h=>hN ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega
theorem n90_z200_u2_3:¬Accepts 90 {2,3} 200 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n90_z162_u2_5:¬Accepts 90 {2,5} 162 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n90_z135_u2:¬Accepts 90 {2} 135:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(90:ℕ).Coprime 135) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(3^3)*(5^1):=by rw [show (1:ℕ)*(3^3)*(5^1)=135 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=3:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=200:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^3) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 ({2}:Finset ℕ)={2,3}:=by decide
      rw [hU] at hTail
      exact n90_z200_u2_3 hTail
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=162:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 5 ({2}:Finset ℕ)={2,5}:=by decide
      rw [hU] at hTail
      exact n90_z162_u2_5 hTail
theorem n90_z195_u2_3:¬Accepts 90 {2,3} 195 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n90_z156_u3_5:¬Accepts 90 {3,5} 156 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n90_z294_u2_3_5_13:¬Accepts 90 {2,3,5,13} 294 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n90_z280_u2_3_7_13:¬Accepts 90 {2,3,7,13} 280 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n90_z285_u2_3_7_13:¬Accepts 90 {2,3,7,13} 285 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n90_z245_u2_3_13:¬Accepts 90 {2,3,13} 245:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(90:ℕ).Coprime 245) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(5^1)*(7^2):=by rw [show (1:ℕ)*(5^1)*(7^2)=245 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=294:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 5 ({2,3,13}:Finset ℕ)={2,3,5,13}:=by decide
      rw [hU] at hTail
      exact n90_z294_u2_3_5_13 hTail
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤2:=le_of_not_gt (fun hh=>(by decide :¬(7:ℕ)^3∣245) ((pow_dvd_pow _ (by omega : 3≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=280:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 7 ({2,3,13}:Finset ℕ)={2,3,7,13}:=by decide
        rw [hU] at hTail
        exact n90_z280_u2_3_7_13 hTail
      · have hz:Z'=285:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^2) (hNext.trans (by decide))
        subst Z'
        have hU:insert 7 ({2,3,13}:Finset ℕ)={2,3,7,13}:=by decide
        rw [hU] at hTail
        exact n90_z285_u2_3_7_13 hTail
theorem n90_z168_u3_5_13:¬Accepts 90 {3,5,13} 168 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n90_z315_u2_3_7_13:¬Accepts 90 {2,3,7,13} 315 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n90_z192_u3_5_7_13:¬Accepts 90 {3,5,7,13} 192 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n90_z160_u3_7_13:¬Accepts 90 {3,7,13} 160:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(90:ℕ).Coprime 160) hC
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
      have hU:insert 2 ({3,7,13}:Finset ℕ)={2,3,7,13}:=by decide
      rw [hU] at hTail
      exact n90_z315_u2_3_7_13 hTail
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=192:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 5 ({3,7,13}:Finset ℕ)={3,5,7,13}:=by decide
      rw [hU] at hTail
      exact n90_z192_u3_5_7_13 hTail
theorem n90_z140_u3_13:¬Accepts 90 {3,13} 140:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(90:ℕ).Coprime 140) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^2)*(5^1)*(7^1):=by rw [show (1:ℕ)*(2^2)*(5^1)*(7^1)=140 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=2:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=245:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^2) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 ({3,13}:Finset ℕ)={2,3,13}:=by decide
      rw [hU] at hTail
      exact n90_z245_u2_3_13 hTail
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=168:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 5 ({3,13}:Finset ℕ)={3,5,13}:=by decide
      rw [hU] at hTail
      exact n90_z168_u3_5_13 hTail
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(7:ℕ)^2∣140) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=160:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 7 ({3,13}:Finset ℕ)={3,7,13}:=by decide
        rw [hU] at hTail
        exact n90_z160_u3_7_13 hTail
theorem n90_z130_u3:¬Accepts 90 {3} 130:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(90:ℕ).Coprime 130) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^1)*(5^1)*(13^1):=by rw [show (1:ℕ)*(2^1)*(5^1)*(13^1)=130 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=195:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 ({3}:Finset ℕ)={2,3}:=by decide
      rw [hU] at hTail
      exact n90_z195_u2_3 hTail
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=156:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 5 ({3}:Finset ℕ)={3,5}:=by decide
      rw [hU] at hTail
      exact n90_z156_u3_5 hTail
    · have hR:r=13:=(Nat.prime_dvd_prime_iff_eq hr pr_13).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(13:ℕ)^2∣130) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=140:=Nat.eq_of_mul_eq_mul_right (by decide :0<(13:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 13 ({3}:Finset ℕ)={3,13}:=by decide
        rw [hU] at hTail
        exact n90_z140_u3_13 hTail
theorem n90_z280_u2_3_5:¬Accepts 90 {2,3,5} 280 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n90_z216_u2_5_7:¬Accepts 90 {2,5,7} 216 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n90_z189_u2_5:¬Accepts 90 {2,5} 189:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(90:ℕ).Coprime 189) hC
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
      have hU:insert 3 ({2,5}:Finset ℕ)={2,3,5}:=by decide
      rw [hU] at hTail
      exact n90_z280_u2_3_5 hTail
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(7:ℕ)^2∣189) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=216:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 7 ({2,5}:Finset ℕ)={2,5,7}:=by decide
        rw [hU] at hTail
        exact n90_z216_u2_5_7 hTail
theorem n90_z160_u3_5:¬Accepts 90 {3,5} 160 := dead_used pr_5 (by decide) (by decide) (by decide)
theorem n90_z108_u5:¬Accepts 90 {5} 108:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(90:ℕ).Coprime 108) hC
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
      have hU:insert 2 ({5}:Finset ℕ)={2,5}:=by decide
      rw [hU] at hTail
      exact n90_z189_u2_5 hTail
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=3:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=160:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^3) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 ({5}:Finset ℕ)={3,5}:=by decide
      rw [hU] at hTail
      exact n90_z160_u3_5 hTail
theorem n90_z90_u:¬Accepts 90 ∅ 90:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(90:ℕ).Coprime 90) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^1)*(3^2)*(5^1):=by rw [show (1:ℕ)*(2^1)*(3^2)*(5^1)=90 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=135:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 (∅:Finset ℕ)={2}:=by decide
      rw [hU] at hTail
      exact n90_z135_u2 hTail
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=2:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=130:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^2) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 (∅:Finset ℕ)={3}:=by decide
      rw [hU] at hTail
      exact n90_z130_u3 hTail
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=108:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 5 (∅:Finset ℕ)={5}:=by decide
      rw [hU] at hTail
      exact n90_z108_u5 hTail
theorem no_paid_walk_90:¬Accepts 90 ∅ 90:=n90_z90_u
#print axioms no_paid_walk_90
theorem n210_z546_u2_3_5:¬Accepts 210 {2,3,5} 546 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n210_z520_u2_3_7:¬Accepts 210 {2,3,7} 520 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n210_z490_u2_3_13:¬Accepts 210 {2,3,13} 490 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n210_z455_u2_3:¬Accepts 210 {2,3} 455:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 455) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(5^1)*(7^1)*(13^1):=by rw [show (1:ℕ)*(5^1)*(7^1)*(13^1)=455 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=546:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 5 ({2,3}:Finset ℕ)={2,3,5}:=by decide
      rw [hU] at hTail
      exact n210_z546_u2_3_5 hTail
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=520:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 7 ({2,3}:Finset ℕ)={2,3,7}:=by decide
      rw [hU] at hTail
      exact n210_z520_u2_3_7 hTail
    · have hR:r=13:=(Nat.prime_dvd_prime_iff_eq hr pr_13).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(13:ℕ)^2∣455) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=490:=Nat.eq_of_mul_eq_mul_right (by decide :0<(13:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 13 ({2,3}:Finset ℕ)={2,3,13}:=by decide
        rw [hU] at hTail
        exact n210_z490_u2_3_13 hTail
theorem n210_z378_u2_5:¬Accepts 210 {2,5} 378 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n210_z360_u2_7:¬Accepts 210 {2,7} 360 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n210_z315_u2:¬Accepts 210 {2} 315:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 315) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(3^2)*(5^1)*(7^1):=by rw [show (1:ℕ)*(3^2)*(5^1)*(7^1)=315 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=2:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=455:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^2) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 ({2}:Finset ℕ)={2,3}:=by decide
      rw [hU] at hTail
      exact n210_z455_u2_3 hTail
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=378:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 5 ({2}:Finset ℕ)={2,5}:=by decide
      rw [hU] at hTail
      exact n210_z378_u2_5 hTail
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=360:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 7 ({2}:Finset ℕ)={2,7}:=by decide
      rw [hU] at hTail
      exact n210_z360_u2_7 hTail
theorem n210_z525_u2_3:¬Accepts 210 {2,3} 525 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n210_z336_u3_5:¬Accepts 210 {3,5} 336 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n210_z762_u2_3_5_7:¬Accepts 210 {2,3,5,7} 762 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n210_z640_u2_3_7_127:¬Accepts 210 {2,3,7,127} 640 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n210_z635_u2_3_7:¬Accepts 210 {2,3,7} 635:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 635) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(5^1)*(127^1):=by rw [show (1:ℕ)*(5^1)*(127^1)=635 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=762:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 5 ({2,3,7}:Finset ℕ)={2,3,5,7}:=by decide
      rw [hU] at hTail
      exact n210_z762_u2_3_5_7 hTail
    · have hR:r=127:=(Nat.prime_dvd_prime_iff_eq hr pr_127).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(127:ℕ)^2∣635) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=640:=Nat.eq_of_mul_eq_mul_right (by decide :0<(127:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 127 ({2,3,7}:Finset ℕ)={2,3,7,127}:=by decide
        rw [hU] at hTail
        exact n210_z640_u2_3_7_127 hTail
theorem n210_z384_u3_5_7:¬Accepts 210 {3,5,7} 384 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n210_z320_u3_7:¬Accepts 210 {3,7} 320:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 320) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^6)*(5^1):=by rw [show (1:ℕ)*(2^6)*(5^1)=320 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=6:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=635:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^6) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 ({3,7}:Finset ℕ)={2,3,7}:=by decide
      rw [hU] at hTail
      exact n210_z635_u2_3_7 hTail
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=384:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 5 ({3,7}:Finset ℕ)={3,5,7}:=by decide
      rw [hU] at hTail
      exact n210_z384_u3_5_7 hTail
theorem n210_z280_u3:¬Accepts 210 {3} 280:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 280) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^3)*(5^1)*(7^1):=by rw [show (1:ℕ)*(2^3)*(5^1)*(7^1)=280 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=3:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=525:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^3) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 ({3}:Finset ℕ)={2,3}:=by decide
      rw [hU] at hTail
      exact n210_z525_u2_3 hTail
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=336:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 5 ({3}:Finset ℕ)={3,5}:=by decide
      rw [hU] at hTail
      exact n210_z336_u3_5 hTail
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=320:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 7 ({3}:Finset ℕ)={3,7}:=by decide
      rw [hU] at hTail
      exact n210_z320_u3_7 hTail
theorem n210_z741_u2_3_5_7:¬Accepts 210 {2,3,5,7} 741 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n210_z686_u2_3_5_13:¬Accepts 210 {2,3,5,13} 686 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n210_z637_u2_3_5:¬Accepts 210 {2,3,5} 637:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 637) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(7^2)*(13^1):=by rw [show (1:ℕ)*(7^2)*(13^1)=637 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=2:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=741:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^2) (hNext.trans (by decide))
      subst Z'
      have hU:insert 7 ({2,3,5}:Finset ℕ)={2,3,5,7}:=by decide
      rw [hU] at hTail
      exact n210_z741_u2_3_5_7 hTail
    · have hR:r=13:=(Nat.prime_dvd_prime_iff_eq hr pr_13).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(13:ℕ)^2∣637) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=686:=Nat.eq_of_mul_eq_mul_right (by decide :0<(13:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 13 ({2,3,5}:Finset ℕ)={2,3,5,13}:=by decide
        rw [hU] at hTail
        exact n210_z686_u2_3_5_13 hTail
theorem n210_z760_u2_3_5_7:¬Accepts 210 {2,3,5,7} 760 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n210_z540_u2_5_7_19:¬Accepts 210 {2,5,7,19} 540 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n210_z513_u2_5_7:¬Accepts 210 {2,5,7} 513:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 513) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(3^3)*(19^1):=by rw [show (1:ℕ)*(3^3)*(19^1)=513 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=3:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=760:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^3) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 ({2,5,7}:Finset ℕ)={2,3,5,7}:=by decide
      rw [hU] at hTail
      exact n210_z760_u2_3_5_7 hTail
    · have hR:r=19:=(Nat.prime_dvd_prime_iff_eq hr pr_19).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(19:ℕ)^2∣513) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=540:=Nat.eq_of_mul_eq_mul_right (by decide :0<(19:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 19 ({2,5,7}:Finset ℕ)={2,5,7,19}:=by decide
        rw [hU] at hTail
        exact n210_z540_u2_5_7_19 hTail
theorem n210_z441_u2_5:¬Accepts 210 {2,5} 441:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 441) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(3^2)*(7^2):=by rw [show (1:ℕ)*(3^2)*(7^2)=441 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=2:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=637:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^2) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 ({2,5}:Finset ℕ)={2,3,5}:=by decide
      rw [hU] at hTail
      exact n210_z637_u2_3_5 hTail
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=2:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=513:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^2) (hNext.trans (by decide))
      subst Z'
      have hU:insert 7 ({2,5}:Finset ℕ)={2,5,7}:=by decide
      rw [hU] at hTail
      exact n210_z513_u2_5_7 hTail
theorem n210_z819_u2_3_5_7:¬Accepts 210 {2,3,5,7} 819 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n210_z448_u3_5_7_13:¬Accepts 210 {3,5,7,13} 448 := dead_used pr_7 (by decide) (by decide) (by decide)
theorem n210_z416_u3_5_7:¬Accepts 210 {3,5,7} 416:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 416) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^5)*(13^1):=by rw [show (1:ℕ)*(2^5)*(13^1)=416 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=5:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=819:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^5) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 ({3,5,7}:Finset ℕ)={2,3,5,7}:=by decide
      rw [hU] at hTail
      exact n210_z819_u2_3_5_7 hTail
    · have hR:r=13:=(Nat.prime_dvd_prime_iff_eq hr pr_13).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(13:ℕ)^2∣416) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=448:=Nat.eq_of_mul_eq_mul_right (by decide :0<(13:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 13 ({3,5,7}:Finset ℕ)={3,5,7,13}:=by decide
        rw [hU] at hTail
        exact n210_z448_u3_5_7_13 hTail
theorem n210_z735_u2_3_5_13:¬Accepts 210 {2,3,5,13} 735 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n210_z456_u3_5_7_13:¬Accepts 210 {3,5,7,13} 456 := dead_used pr_3 (by decide) (by decide) (by decide)
theorem n210_z392_u3_5_13:¬Accepts 210 {3,5,13} 392:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 392) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^3)*(7^2):=by rw [show (1:ℕ)*(2^3)*(7^2)=392 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=3:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=735:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^3) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 ({3,5,13}:Finset ℕ)={2,3,5,13}:=by decide
      rw [hU] at hTail
      exact n210_z735_u2_3_5_13 hTail
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=2:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=456:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^2) (hNext.trans (by decide))
      subst Z'
      have hU:insert 7 ({3,5,13}:Finset ℕ)={3,5,7,13}:=by decide
      rw [hU] at hTail
      exact n210_z456_u3_5_7_13 hTail
theorem n210_z364_u3_5:¬Accepts 210 {3,5} 364:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 364) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^2)*(7^1)*(13^1):=by rw [show (1:ℕ)*(2^2)*(7^1)*(13^1)=364 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=2:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=637:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^2) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 ({3,5}:Finset ℕ)={2,3,5}:=by decide
      rw [hU] at hTail
      exact n210_z637_u2_3_5 hTail
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=416:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 7 ({3,5}:Finset ℕ)={3,5,7}:=by decide
      rw [hU] at hTail
      exact n210_z416_u3_5_7 hTail
    · have hR:r=13:=(Nat.prime_dvd_prime_iff_eq hr pr_13).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(13:ℕ)^2∣364) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=392:=Nat.eq_of_mul_eq_mul_right (by decide :0<(13:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 13 ({3,5}:Finset ℕ)={3,5,13}:=by decide
        rw [hU] at hTail
        exact n210_z392_u3_5_13 hTail
theorem n210_z567_u2_5_7:¬Accepts 210 {2,5,7} 567 := dead_used pr_7 (by decide) (by decide) (by decide)
theorem n210_z288_u5_7:¬Accepts 210 {5,7} 288:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 288) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^5)*(3^2):=by rw [show (1:ℕ)*(2^5)*(3^2)=288 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=5:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=567:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^5) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 ({5,7}:Finset ℕ)={2,5,7}:=by decide
      rw [hU] at hTail
      exact n210_z567_u2_5_7 hTail
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=2:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=416:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^2) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 ({5,7}:Finset ℕ)={3,5,7}:=by decide
      rw [hU] at hTail
      exact n210_z416_u3_5_7 hTail
theorem n210_z252_u5:¬Accepts 210 {5} 252:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 252) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^2)*(3^2)*(7^1):=by rw [show (1:ℕ)*(2^2)*(3^2)*(7^1)=252 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=2:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=441:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^2) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 ({5}:Finset ℕ)={2,5}:=by decide
      rw [hU] at hTail
      exact n210_z441_u2_5 hTail
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=2:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=364:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^2) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 ({5}:Finset ℕ)={3,5}:=by decide
      rw [hU] at hTail
      exact n210_z364_u3_5 hTail
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=288:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 7 ({5}:Finset ℕ)={5,7}:=by decide
      rw [hU] at hTail
      exact n210_z288_u5_7 hTail
theorem n210_z620_u2_3_7:¬Accepts 210 {2,3,7} 620 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n210_z558_u2_5_7:¬Accepts 210 {2,5,7} 558 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n210_z480_u2_7_31:¬Accepts 210 {2,7,31} 480 := dead_used pr_2 (by decide) (by decide) (by decide)
theorem n210_z465_u2_7:¬Accepts 210 {2,7} 465:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 465) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(3^1)*(5^1)*(31^1):=by rw [show (1:ℕ)*(3^1)*(5^1)*(31^1)=465 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=620:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 ({2,7}:Finset ℕ)={2,3,7}:=by decide
      rw [hU] at hTail
      exact n210_z620_u2_3_7 hTail
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=558:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 5 ({2,7}:Finset ℕ)={2,5,7}:=by decide
      rw [hU] at hTail
      exact n210_z558_u2_5_7 hTail
    · have hR:r=31:=(Nat.prime_dvd_prime_iff_eq hr pr_31).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(31:ℕ)^2∣465) ((pow_dvd_pow _ (by omega : 2≤e)).trans hCost))
      interval_cases e
      · have hz:Z'=480:=Nat.eq_of_mul_eq_mul_right (by decide :0<(31:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        have hU:insert 31 ({2,7}:Finset ℕ)={2,7,31}:=by decide
        rw [hU] at hTail
        exact n210_z480_u2_7_31 hTail
theorem n210_z240_u7:¬Accepts 210 {7} 240:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 240) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^4)*(3^1)*(5^1):=by rw [show (1:ℕ)*(2^4)*(3^1)*(5^1)=240 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=4:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=465:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^4) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 ({7}:Finset ℕ)={2,7}:=by decide
      rw [hU] at hTail
      exact n210_z465_u2_7 hTail
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=320:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 ({7}:Finset ℕ)={3,7}:=by decide
      rw [hU] at hTail
      exact n210_z320_u3_7 hTail
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=288:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 5 ({7}:Finset ℕ)={5,7}:=by decide
      rw [hU] at hTail
      exact n210_z288_u5_7 hTail
theorem n210_z210_u:¬Accepts 210 ∅ 210:=by
  intro hA
  cases hA with
  | done hC => exact (by decide :¬(210:ℕ).Coprime 210) hC
  | @next _ _ r e Z' hr hNew he hCost hNext hTail =>
    have hD:r∣(1:ℕ)*(2^1)*(3^1)*(5^1)*(7^1):=by rw [show (1:ℕ)*(2^1)*(3^1)*(5^1)*(7^1)=210 by norm_num];exact (dvd_pow_self _ (by omega)).trans hCost
    simp only [hr.dvd_mul] at hD
    rcases hD with ((((h|h)|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=315:=Nat.eq_of_mul_eq_mul_right (by decide :0<(2:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 2 (∅:Finset ℕ)={2}:=by decide
      rw [hU] at hTail
      exact n210_z315_u2 hTail
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=280:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 3 (∅:Finset ℕ)={3}:=by decide
      rw [hU] at hTail
      exact n210_z280_u3 hTail
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=252:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 5 (∅:Finset ℕ)={5}:=by decide
      rw [hU] at hTail
      exact n210_z252_u5 hTail
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e=1:=(full_target_cost (by decide) hr (by decide) he hCost hNext hTail).trans (val_cert hr (by decide) (by decide) (by decide))
      subst e
      have hz:Z'=240:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^1) (hNext.trans (by decide))
      subst Z'
      have hU:insert 7 (∅:Finset ℕ)={7}:=by decide
      rw [hU] at hTail
      exact n210_z240_u7 hTail
theorem no_paid_walk_210:¬Accepts 210 ∅ 210:=n210_z210_u
#print axioms no_paid_walk_210
end PaidWalkNegativeCertificates
