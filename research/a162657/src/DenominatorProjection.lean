import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
namespace DenominatorProjection
open ArithmeticFunction
abbrev sig := sigma 1
def D (m : ℕ) : ℕ := m / m.gcd (sig m)

theorem cross_gcd {a b c : ℕ} (ha : 0<a) :
    a.gcd (b*c) = a.gcd b * (a/(a.gcd b)).gcd c := by
  let g := a.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ ha
  have ha' : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb' : g*(b/g)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hC : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  change a.gcd (b*c)=g*(a/g).gcd c
  calc
    _ = (g*(a/g)).gcd (g*((b/g)*c)) := by rw [←mul_assoc,ha',hb']
    _ = g*(a/g).gcd ((b/g)*c) := Nat.gcd_mul_left _ _ _
    _ = g*(a/g).gcd c := by
      rw [Nat.gcd_comm (a/g),hC.symm.gcd_mul_left_cancel c,Nat.gcd_comm c]

theorem cross_reduce {a b c : ℕ} (ha : 0<a) :
    a / a.gcd (b*c) = (a/a.gcd b) / (a/a.gcd b).gcd c := by
  let g := a.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ ha
  have he : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  rw [cross_gcd ha]
  change a/(g*(a/g).gcd c)=(a/g)/((a/g).gcd c)
  calc
    _=(g*(a/g))/(g*((a/g).gcd c)) := congrArg (fun t => t/(g*(a/g).gcd c)) he.symm
    _=_ := Nat.mul_div_mul_left _ _ hg

/-- Exact denominator projection for any two coprime blocks.
Both cross-cancellation factors are required. -/
theorem projection {u v : ℕ} (hu : 0<u) (hv : 0<v) (hUV : u.Coprime v) :
    D (u*v) = (D u/(D u).gcd (sig v)) * (D v/(D v).gcd (sig u)) := by
  unfold D
  rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
    ArithmeticFunction.isMultiplicative_sigma hUV,
    Nat.gcd_comm (u*v), hUV.gcd_mul,
    Nat.gcd_comm (sig u*sig v) u, Nat.gcd_comm (sig u*sig v) v,
    Nat.mul_div_mul_comm (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _),
    cross_reduce hu,mul_comm (sig u) (sig v),cross_reduce hv]

theorem projection_factor {u v N : ℕ} (hu : 0<u) (hv : 0<v)
    (hUV : u.Coprime v) (hVN : v.Coprime N) (hD : D (u*v)=N) :
    ∃ d : ℕ, d∣sig v ∧ D u=N*d := by
  let A := D u/(D u).gcd (sig v)
  let B := D v/(D v).gcd (sig u)
  have hAB : A*B=N := (projection hu hv hUV).symm.trans hD
  have hBv : B∣v := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (D v) (sig u))).trans
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left v (sig v)))
  have hBN : B∣N := ⟨A,hAB.symm.trans (mul_comm _ _)⟩
  have hB1 : B=1 := Nat.eq_one_of_dvd_one (hVN ▸ Nat.dvd_gcd hBv hBN)
  have hA : A=N := by rwa [hB1,mul_one] at hAB
  let d := (D u).gcd (sig v)
  have hd : d∣D u := Nat.gcd_dvd_left _ _
  have hEq : D u=A*d := (Nat.div_mul_cancel hd).symm
  exact ⟨d,Nat.gcd_dvd_right _ _,hEq.trans (congrArg (fun a=>a*d) hA)⟩

theorem odd_part_projection {u e N : ℕ} (hu : 0<u) (hOddU : Odd u)
    (hOddN : Odd N) (hD : D (u*2^e)=N) :
    ∃ d : ℕ, d∣sig (2^e) ∧ D u=N*d := by
  have hu2 : (2:ℕ).Coprime u := Nat.coprime_two_left.mpr hOddU
  have hn2 : (2:ℕ).Coprime N := Nat.coprime_two_left.mpr hOddN
  exact projection_factor hu (by positivity) (hu2.symm.pow_right _) (hn2.pow_left _) hD

#print axioms projection
#print axioms projection_factor
#print axioms odd_part_projection
end DenominatorProjection
