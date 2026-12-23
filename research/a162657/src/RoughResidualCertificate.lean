import ResidualStateClosure
namespace RoughResidualCertificate
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid ResidualStateClosure
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
theorem pr_2:(2:ℕ).Prime := by decide
theorem pr_3:(3:ℕ).Prime := by decide
theorem pr_5:(5:ℕ).Prime := by decide
theorem pr_7:(7:ℕ).Prime := by decide
theorem pr_13:(13:ℕ).Prime := by decide
theorem pr_79:(79:ℕ).Prime := by decide
theorem pr_431:(431:ℕ).Prime := by decide
theorem pr_631:(631:ℕ).Prime := by decide
theorem pr_1723:(1723:ℕ).Prime := by decide
def W1723:Finset ℕ:={1723,1724,1728,2304,2496,2560,2688,3072,3328,3584,4096}
def U1723:Finset ℕ:={4,6,8,13,14,40,432,1724}
theorem closed1723:Closed W1723 U1723 := by
  intro Z hZ r e Z' hr hr2 he hPay hNext
  simp only [W1723,mem_insert,mem_singleton] at hZ
  rcases hZ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hD:r∣(1:ℕ)*(1723^1):=by rw [show (1:ℕ)*(1723^1)=1723 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with (h|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=1723:=(Nat.prime_dvd_prime_iff_eq hr pr_1723).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(1723:ℕ)^2∣1723) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=1724:=Nat.eq_of_mul_eq_mul_right (by decide :0<(1723:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^2)*(431^1):=by rw [show (1:ℕ)*(2^2)*(431^1)=1724 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=431:=(Nat.prime_dvd_prime_iff_eq hr pr_431).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(431:ℕ)^2∣1724) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=1728:=Nat.eq_of_mul_eq_mul_right (by decide :0<(431:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^6)*(3^3):=by rw [show (1:ℕ)*(2^6)*(3^3)=1728 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤3:=le_of_not_gt (fun hh=>(by decide :¬(3:ℕ)^4∣1728) ((pow_dvd_pow _ (by omega : 4≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=2304:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
      · have hZeq:Z'=2496:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^2) (hNext.trans (by decide))
        subst Z'
        decide
      · have hZeq:Z'=2560:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^3) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^8)*(3^2):=by rw [show (1:ℕ)*(2^8)*(3^2)=2304 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤2:=le_of_not_gt (fun hh=>(by decide :¬(3:ℕ)^3∣2304) ((pow_dvd_pow _ (by omega : 3≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=3072:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
      · have hZeq:Z'=3328:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^2) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^6)*(3^1)*(13^1):=by rw [show (1:ℕ)*(2^6)*(3^1)*(13^1)=2496 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(3:ℕ)^2∣2496) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=3328:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
    · have hR:r=13:=(Nat.prime_dvd_prime_iff_eq hr pr_13).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(13:ℕ)^2∣2496) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=2688:=Nat.eq_of_mul_eq_mul_right (by decide :0<(13:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^9)*(5^1):=by rw [show (1:ℕ)*(2^9)*(5^1)=2560 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(5:ℕ)^2∣2560) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=3072:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^7)*(3^1)*(7^1):=by rw [show (1:ℕ)*(2^7)*(3^1)*(7^1)=2688 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(3:ℕ)^2∣2688) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=3584:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(7:ℕ)^2∣2688) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=3072:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^10)*(3^1):=by rw [show (1:ℕ)*(2^10)*(3^1)=3072 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(3:ℕ)^2∣3072) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=4096:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^8)*(13^1):=by rw [show (1:ℕ)*(2^8)*(13^1)=3328 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=13:=(Nat.prime_dvd_prime_iff_eq hr pr_13).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(13:ℕ)^2∣3328) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=3584:=Nat.eq_of_mul_eq_mul_right (by decide :0<(13:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^9)*(7^1):=by rw [show (1:ℕ)*(2^9)*(7^1)=3584 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(7:ℕ)^2∣3584) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=4096:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^12):=by rw [show (1:ℕ)*(2^12)=4096 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with (h|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
theorem quiet1723 {p H:ℕ} (hp:p.Prime) (hU:∀u∈U1723,¬p∣u) (hB:AcyclicPoweredBank.Bank H) (hPay:Den H∣1723):¬p∣sig H :=
  acyclic_quiet (by decide) hp (by decide) closed1723 hU hB hPay
#print axioms quiet1723
def W1893:Finset ℕ:={1893,1896,1920,2304,2524,2528,2560,3072,3328,3584,4096}
def U1893:Finset ℕ:={4,6,8,13,14,80,632}
theorem closed1893:Closed W1893 U1893 := by
  intro Z hZ r e Z' hr hr2 he hPay hNext
  simp only [W1893,mem_insert,mem_singleton] at hZ
  rcases hZ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hD:r∣(1:ℕ)*(3^1)*(631^1):=by rw [show (1:ℕ)*(3^1)*(631^1)=1893 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(3:ℕ)^2∣1893) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=2524:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
    · have hR:r=631:=(Nat.prime_dvd_prime_iff_eq hr pr_631).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(631:ℕ)^2∣1893) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=1896:=Nat.eq_of_mul_eq_mul_right (by decide :0<(631:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^3)*(3^1)*(79^1):=by rw [show (1:ℕ)*(2^3)*(3^1)*(79^1)=1896 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(3:ℕ)^2∣1896) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=2528:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
    · have hR:r=79:=(Nat.prime_dvd_prime_iff_eq hr pr_79).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(79:ℕ)^2∣1896) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=1920:=Nat.eq_of_mul_eq_mul_right (by decide :0<(79:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^7)*(3^1)*(5^1):=by rw [show (1:ℕ)*(2^7)*(3^1)*(5^1)=1920 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(3:ℕ)^2∣1920) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=2560:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(5:ℕ)^2∣1920) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=2304:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^8)*(3^2):=by rw [show (1:ℕ)*(2^8)*(3^2)=2304 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤2:=le_of_not_gt (fun hh=>(by decide :¬(3:ℕ)^3∣2304) ((pow_dvd_pow _ (by omega : 3≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=3072:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
      · have hZeq:Z'=3328:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^2) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^2)*(631^1):=by rw [show (1:ℕ)*(2^2)*(631^1)=2524 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=631:=(Nat.prime_dvd_prime_iff_eq hr pr_631).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(631:ℕ)^2∣2524) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=2528:=Nat.eq_of_mul_eq_mul_right (by decide :0<(631:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^5)*(79^1):=by rw [show (1:ℕ)*(2^5)*(79^1)=2528 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=79:=(Nat.prime_dvd_prime_iff_eq hr pr_79).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(79:ℕ)^2∣2528) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=2560:=Nat.eq_of_mul_eq_mul_right (by decide :0<(79:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^9)*(5^1):=by rw [show (1:ℕ)*(2^9)*(5^1)=2560 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(5:ℕ)^2∣2560) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=3072:=Nat.eq_of_mul_eq_mul_right (by decide :0<(5:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^10)*(3^1):=by rw [show (1:ℕ)*(2^10)*(3^1)=3072 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(3:ℕ)^2∣3072) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=4096:=Nat.eq_of_mul_eq_mul_right (by decide :0<(3:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^8)*(13^1):=by rw [show (1:ℕ)*(2^8)*(13^1)=3328 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=13:=(Nat.prime_dvd_prime_iff_eq hr pr_13).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(13:ℕ)^2∣3328) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=3584:=Nat.eq_of_mul_eq_mul_right (by decide :0<(13:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^9)*(7^1):=by rw [show (1:ℕ)*(2^9)*(7^1)=3584 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
    · have hR:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      have hE:e≤1:=le_of_not_gt (fun hh=>(by decide :¬(7:ℕ)^2∣3584) ((pow_dvd_pow _ (by omega : 2≤e)).trans hPay))
      interval_cases e
      · have hZeq:Z'=4096:=Nat.eq_of_mul_eq_mul_right (by decide :0<(7:ℕ)^1) (hNext.trans (by decide))
        subst Z'
        decide
  · have hD:r∣(1:ℕ)*(2^12):=by rw [show (1:ℕ)*(2^12)=4096 by norm_num];exact (dvd_pow_self _ (by omega)).trans hPay
    simp only [hr.dvd_mul] at hD
    rcases hD with (h|h)
    · exact False.elim (hr.not_dvd_one h)
    · have hR:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 hR)
theorem quiet1893 {p H:ℕ} (hp:p.Prime) (hU:∀u∈U1893,¬p∣u) (hB:AcyclicPoweredBank.Bank H) (hPay:Den H∣1893):¬p∣sig H :=
  acyclic_quiet (by decide) hp (by decide) closed1893 hU hB hPay
#print axioms quiet1893
end RoughResidualCertificate
