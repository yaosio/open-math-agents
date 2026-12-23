import SquarefreeClosureObstruction
import FuelModPower
namespace PoweredOnlyContrast
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
theorem pr_2 : (2:ℕ).Prime := by decide
theorem pr_3 : (3:ℕ).Prime := by decide
theorem pr_5 : (5:ℕ).Prime := by decide
theorem pr_7 : (7:ℕ).Prime := by decide
theorem pr_11 : (11:ℕ).Prime := by decide
theorem pr_19 : (19:ℕ).Prime := by decide
theorem pr_37 : (37:ℕ).Prime := by decide
theorem pr_61 : (61:ℕ).Prime := by decide
theorem pr_71 : (71:ℕ).Prime := by decide
theorem pr_73 : (73:ℕ).Prime := by decide
theorem pr_89 : (89:ℕ).Prime := by decide
theorem pr_97 : (97:ℕ).Prime := by decide
theorem pr_107 : (107:ℕ).Prime := by decide
theorem pr_139 : (139:ℕ).Prime := by decide
theorem pr_149 : (149:ℕ).Prime := by decide
theorem pr_151 : (151:ℕ).Prime := by decide
theorem pr_163 : (163:ℕ).Prime := by decide
theorem pr_191 : (191:ℕ).Prime := by decide
theorem pr_193 : (193:ℕ).Prime := by decide
theorem pr_389 : (389:ℕ).Prime := by decide
theorem pr_401 : (401:ℕ).Prime := by decide
theorem pr_503 : (503:ℕ).Prime := by decide
theorem pr_641 : (641:ℕ).Prime := by decide
theorem pr_751 : (751:ℕ).Prime := by decide
theorem pr_1069 : (1069:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=6) (f:=12) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^2)*(3^1)*(89^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((h|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3:=(Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=89:=(Nat.prime_dvd_prime_iff_eq hq pr_89).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_1283 : (1283:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=12) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(641^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((h|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=641:=(Nat.prime_dvd_prime_iff_eq hq pr_641).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_1801 : (1801:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=11) (f:=12) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^3)*(3^2)*(5^2):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((h|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3:=(Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=5:=(Nat.prime_dvd_prime_iff_eq hq pr_5).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_2293 : (2293:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=13) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^2)*(3^1)*(191^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((h|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3:=(Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=191:=(Nat.prime_dvd_prime_iff_eq hq pr_191).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_9173 : (9173:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=15) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^2)*(2293^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((h|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=2293:=(Nat.prime_dvd_prime_iff_eq hq pr_2293).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_12829 : (12829:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=15) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^2)*(3^1)*(1069^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((h|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3:=(Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=1069:=(Nat.prime_dvd_prime_iff_eq hq pr_1069).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_25657 : (25657:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=5) (f:=16) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^3)*(3^1)*(1069^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((h|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3:=(Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=1069:=(Nat.prime_dvd_prime_iff_eq hq pr_1069).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_34883 : (34883:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=17) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(107^1)*(163^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((h|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=107:=(Nat.prime_dvd_prime_iff_eq hq pr_107).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=163:=(Nat.prime_dvd_prime_iff_eq hq pr_163).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_146767 : (146767:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=3) (f:=19) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(3^1)*(61^1)*(401^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((((h|h)|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3:=(Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=61:=(Nat.prime_dvd_prime_iff_eq hq pr_61).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=401:=(Nat.prime_dvd_prime_iff_eq hq pr_401).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_12914023 : (12914023:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=3) (f:=25) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(3^1)*(11^1)*(389^1)*(503^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((((h|h)|h)|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3:=(Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=11:=(Nat.prime_dvd_prime_iff_eq hq pr_11).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=389:=(Nat.prime_dvd_prime_iff_eq hq pr_389).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=503:=(Nat.prime_dvd_prime_iff_eq hq pr_503).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_39627089 : (39627089:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=3) (f:=27) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^4)*(71^1)*(34883^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((h|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=71:=(Nat.prime_dvd_prime_iff_eq hq pr_71).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=34883:=(Nat.prime_dvd_prime_iff_eq hq pr_34883).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_77484139 : (77484139:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=28) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(3^1)*(12914023^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((h|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3:=(Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=12914023:=(Nat.prime_dvd_prime_iff_eq hq pr_12914023).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_79254179 : (79254179:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=28) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(39627089^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((h|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=39627089:=(Nat.prime_dvd_prime_iff_eq hq pr_39627089).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_1394714501 : (1394714501:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=32) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^2)*(5^3)*(97^1)*(149^1)*(193^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((((h|h)|h)|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=5:=(Nat.prime_dvd_prime_iff_eq hq pr_5).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=97:=(Nat.prime_dvd_prime_iff_eq hq pr_97).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=149:=(Nat.prime_dvd_prime_iff_eq hq pr_149).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=193:=(Nat.prime_dvd_prime_iff_eq hq pr_193).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_153436090543 : (153436090543:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=3) (f:=39) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(3^1)*(7^1)*(37^1)*(73^1)*(751^1)*(1801^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3:=(Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=7:=(Nat.prime_dvd_prime_iff_eq hq pr_7).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=37:=(Nat.prime_dvd_prime_iff_eq hq pr_37).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=73:=(Nat.prime_dvd_prime_iff_eq hq pr_73).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=751:=(Nat.prime_dvd_prime_iff_eq hq pr_751).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=1801:=(Nat.prime_dvd_prime_iff_eq hq pr_1801).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
def W_19_73:Finset ℕ:={3,5,7,11,139,9173,146767,79254179,153436090543}
theorem closed_19_73 : ∀s∈W_19_73,∀r:ℕ,r.Prime → r≠2 → (r∣s+1) → r∈W_19_73:=by
  intro s hs r hr hr2 hd
  simp only [W_19_73,Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hD:r∣(1:ℕ)*(2^2):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with (h|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
  · have hD:r∣(1:ℕ)*(2^1)*(3^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
  · have hD:r∣(1:ℕ)*(2^3):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with (h|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
  · have hD:r∣(1:ℕ)*(2^2)*(3^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
  · have hD:r∣(1:ℕ)*(2^2)*(5^1)*(7^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
    · have he:r=7:=(Nat.prime_dvd_prime_iff_eq hr pr_7).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
  · have hD:r∣(1:ℕ)*(2^1)*(3^1)*(11^1)*(139^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with ((((h|h)|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
    · have he:r=11:=(Nat.prime_dvd_prime_iff_eq hr pr_11).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
    · have he:r=139:=(Nat.prime_dvd_prime_iff_eq hr pr_139).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
  · have hD:r∣(1:ℕ)*(2^4)*(9173^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=9173:=(Nat.prime_dvd_prime_iff_eq hr pr_9173).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
  · have hD:r∣(1:ℕ)*(2^2)*(3^3)*(5^1)*(146767^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with ((((h|h)|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
    · have he:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
    · have he:r=146767:=(Nat.prime_dvd_prime_iff_eq hr pr_146767).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
  · have hD:r∣(1:ℕ)*(2^4)*(11^2)*(79254179^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=11:=(Nat.prime_dvd_prime_iff_eq hr pr_11).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
    · have he:r=79254179:=(Nat.prime_dvd_prime_iff_eq hr pr_79254179).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
theorem no_squarefree_19_73 {R:ℕ} (hR:0<R) (hOdd:R.Coprime 2) (hSq:Squarefree R) (hPay:Den R∣G 73 7):v 19 (sig R)=0:=by
  have hG:G 73 7=153436090543:=by
    apply Nat.eq_of_mul_eq_mul_left (by decide :0<73-1)
    exact (G_sub_one 73 7 (by decide)).trans (by norm_num)
  rw [hG] at hPay
  refine SquarefreeClosureObstruction.no_charge (by decide :0<153436090543) hR hOdd hSq hPay W_19_73 ?_ closed_19_73 ?_
  · intro r hr hr2 hd
    have he:r=153436090543:=(Nat.prime_dvd_prime_iff_eq hr pr_153436090543).mp hd
    subst r;decide
  · intro s hs
    simp only [W_19_73,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
#print axioms no_squarefree_19_73
def W_13_193:Finset ℕ:={3,5,19,107,151,1283,12829,25657,77484139,1394714501}
theorem closed_13_193 : ∀s∈W_13_193,∀r:ℕ,r.Prime → r≠2 → (r∣s+1) → r∈W_13_193:=by
  intro s hs r hr hr2 hd
  simp only [W_13_193,Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hD:r∣(1:ℕ)*(2^2):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with (h|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
  · have hD:r∣(1:ℕ)*(2^1)*(3^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
  · have hD:r∣(1:ℕ)*(2^2)*(5^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
  · have hD:r∣(1:ℕ)*(2^2)*(3^3):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
  · have hD:r∣(1:ℕ)*(2^3)*(19^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=19:=(Nat.prime_dvd_prime_iff_eq hr pr_19).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
  · have hD:r∣(1:ℕ)*(2^2)*(3^1)*(107^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
    · have he:r=107:=(Nat.prime_dvd_prime_iff_eq hr pr_107).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
  · have hD:r∣(1:ℕ)*(2^1)*(5^1)*(1283^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
    · have he:r=1283:=(Nat.prime_dvd_prime_iff_eq hr pr_1283).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
  · have hD:r∣(1:ℕ)*(2^1)*(12829^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with ((h|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=12829:=(Nat.prime_dvd_prime_iff_eq hr pr_12829).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
  · have hD:r∣(1:ℕ)*(2^2)*(5^1)*(151^1)*(25657^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with ((((h|h)|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=5:=(Nat.prime_dvd_prime_iff_eq hr pr_5).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
    · have he:r=151:=(Nat.prime_dvd_prime_iff_eq hr pr_151).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
    · have he:r=25657:=(Nat.prime_dvd_prime_iff_eq hr pr_25657).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
  · have hD:r∣(1:ℕ)*(2^1)*(3^2)*(77484139^1):=by convert hd using 1 <;> norm_num
    simp only [hr.dvd_mul] at hD
    rcases hD with (((h|h)|h)|h)
    · exact False.elim (hr.not_dvd_one h)
    · have he:r=2:=(Nat.prime_dvd_prime_iff_eq hr pr_2).mp (hr.dvd_of_dvd_pow h)
      exact False.elim (hr2 he)
    · have he:r=3:=(Nat.prime_dvd_prime_iff_eq hr pr_3).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
    · have he:r=77484139:=(Nat.prime_dvd_prime_iff_eq hr pr_77484139).mp (hr.dvd_of_dvd_pow h)
      subst r
      decide
theorem no_squarefree_13_193 {R:ℕ} (hR:0<R) (hOdd:R.Coprime 2) (hSq:Squarefree R) (hPay:Den R∣G 193 5):v 13 (sig R)=0:=by
  have hG:G 193 5=1394714501:=by
    apply Nat.eq_of_mul_eq_mul_left (by decide :0<193-1)
    exact (G_sub_one 193 5 (by decide)).trans (by norm_num)
  rw [hG] at hPay
  refine SquarefreeClosureObstruction.no_charge (by decide :0<1394714501) hR hOdd hSq hPay W_13_193 ?_ closed_13_193 ?_
  · intro r hr hr2 hd
    have he:r=1394714501:=(Nat.prime_dvd_prime_iff_eq hr pr_1394714501).mp hd
    subst r;decide
  · intro s hs
    simp only [W_13_193,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
#print axioms no_squarefree_13_193
theorem no_fixed_row {p q a b x R:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (ha:0<a) (hb:0<b) (hR:0<R) (hRC:R.Coprime (p*q))
    (hP0:v p (G q (b+1))=0) (hRP:v p (sig R)=0) (hQ:q∣G p (a+1)):
    Den (p^x*q^b*R)≠p^a*q^b:=by
  intro h
  obtain ⟨hx,hy,_⟩:=(PairFundedModes.funded_ledger hp hq hpq ha hb hR hRC).mp h
  rw [hP0,hRP] at hx
  have he:x=a:=by omega
  rw [he] at hy
  have hPos:0<v q (G p (a+1)):=hq.factorization_pos_of_dvd (Gpos p (a+1) (by omega)).ne' hQ
  omega

theorem contrast_19_73 :
    (∀x R:ℕ,0<R → R.Coprime 2 → R.Coprime (19*73) → Squarefree R → (Den R∣G 73 7) →
      Den (19^x*73^6*R)≠19^35*73^6)∧
    (∃m:ℕ,0<m∧Den m=19^35*73^6):=by
  refine ⟨?_,PoweredDescendantExamples.family_19_73 35 6 (by decide) (by decide) (by decide)⟩
  intro x R hR hOdd hRC hSq hPay
  have hG:G 73 7=153436090543:=by
    apply Nat.eq_of_mul_eq_mul_left (by decide :0<73-1)
    exact (G_sub_one 73 7 (by decide)).trans (by norm_num)
  have hP0:v 19 (G 73 (6+1))=0:=by
    change v 19 (G 73 7)=0
    rw [hG]
    exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬19∣153436090543)
  have hQ:73∣G 19 (35+1):=by
    change 73∣G 19 36
    have hpG:G 19 36=602361393336884240044469468574373800848973960:=by
      apply Nat.eq_of_mul_eq_mul_left (by decide :0<19-1)
      exact (G_sub_one 19 36 (by decide)).trans (by norm_num)
    rw [hpG];decide
  exact no_fixed_row PoweredDescendantExamples.pr_19 PoweredDescendantExamples.pr_73 (by decide) (by decide) (by decide)
    hR hRC hP0 (no_squarefree_19_73 hR hOdd hSq hPay) hQ
#print axioms contrast_19_73
theorem contrast_13_193 :
    (∀x R:ℕ,0<R → R.Coprime 2 → R.Coprime (13*193) → Squarefree R → (Den R∣G 193 5) →
      Den (13^x*193^4*R)≠13^63*193^4)∧
    (∃m:ℕ,0<m∧Den m=13^63*193^4):=by
  refine ⟨?_,PoweredDescendantExamples.family_13_193 63 4 (by decide) (by decide) (by decide)⟩
  intro x R hR hOdd hRC hSq hPay
  have hG:G 193 5=1394714501:=by
    apply Nat.eq_of_mul_eq_mul_left (by decide :0<193-1)
    exact (G_sub_one 193 5 (by decide)).trans (by norm_num)
  have hP0:v 13 (G 193 (4+1))=0:=by
    change v 13 (G 193 5)=0
    rw [hG]
    exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬13∣1394714501)
  have hQ:193∣G 13 (63+1):=by
    change 193∣G 13 64
    have hpG:G 13 64=16337789702563422777554980035297167952033606667009648965799246986854080:=by
      apply Nat.eq_of_mul_eq_mul_left (by decide :0<13-1)
      exact (G_sub_one 13 64 (by decide)).trans (by norm_num)
    rw [hpG];decide
  exact no_fixed_row PoweredDescendantExamples.pr_13 PoweredDescendantExamples.pr_193 (by decide) (by decide) (by decide)
    hR hRC hP0 (no_squarefree_13_193 hR hOdd hSq hPay) hQ
#print axioms contrast_13_193
end PoweredOnlyContrast
