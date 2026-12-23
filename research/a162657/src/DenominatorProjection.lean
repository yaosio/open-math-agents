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


/-- Even when the desired denominator is even, the odd part of a
witness realizes its odd part times a divisor of sigma(2^e). -/
theorem odd_part_projection_any {u e N a : ℕ} (hu : 0<u) (hOddU : Odd u)
    (hOddN : Odd N) (hD : D (u*2^e)=N*2^a) :
    ∃ d : ℕ, d∣sig (2^e) ∧ D u=N*d := by
  let V := 2^e
  let A := D u/(D u).gcd (sig V)
  let B := D V/(D V).gcd (sig u)
  have hu2 : (2:ℕ).Coprime u := Nat.coprime_two_left.mpr hOddU
  have hn2 : (2:ℕ).Coprime N := Nat.coprime_two_left.mpr hOddN
  have hAB : A*B=N*2^a := (projection hu (by positivity)
    (hu2.symm.pow_right _)).symm.trans hD
  have hAu : A∣u := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (D u) (sig V))).trans
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left u (sig u)))
  have hBV : B∣V := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (D V) (sig u))).trans
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left V (sig V)))
  have hA2 : A.Coprime (2^a) := (hu2.symm.coprime_dvd_left hAu).pow_right _
  have hNB : N.Coprime B := (hn2.symm.pow_right e).coprime_dvd_right hBV
  have hAN : A∣N := hA2.dvd_of_dvd_mul_right ⟨B,hAB.symm⟩
  have hNA : N∣A := hNB.dvd_of_dvd_mul_right ⟨2^a,hAB⟩
  have hA : A=N := Nat.dvd_antisymm hAN hNA
  let d := (D u).gcd (sig V)
  have hEq : D u=A*d := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  exact ⟨d,Nat.gcd_dvd_right _ _,hEq.trans (congrArg (fun x=>x*d) hA)⟩


/-- The two coordinates are independently forced by the target's
unitary split. No squarefree assumption is used. -/
theorem split_exact {u v N : ℕ} (hu : 0<u) (hv : 0<v) (hUV : u.Coprime v) :
    D (u*v)=N ↔
      D u/(D u).gcd (sig v)=N.gcd u ∧
      D v/(D v).gcd (sig u)=N/(N.gcd u) := by
  let A := D u/(D u).gcd (sig v)
  let B := D v/(D v).gcd (sig u)
  have hAu : A∣u := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (D u) (sig v))).trans
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left u (sig u)))
  have hBv : B∣v := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (D v) (sig u))).trans
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left v (sig v)))
  have hc : B.Coprime u := hUV.symm.coprime_dvd_left hBv
  have hD := projection hu hv hUV
  change D (u*v)=N ↔ A=N.gcd u ∧ B=N/(N.gcd u)
  have hApos : 0<A := by
    unfold A D
    have hg := Nat.gcd_pos_of_pos_left (sig u) hu
    have hDu : 0<u/u.gcd (sig u) := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) hg
    exact Nat.div_pos (Nat.le_of_dvd hDu (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ hDu)
  constructor
  · intro he
    have hab : A*B=N := hD.symm.trans he
    have hAn : A=N.gcd u := by
      rw [←hab,hc.gcd_mul_right_cancel A,Nat.gcd_eq_left hAu]
    refine ⟨hAn,?_⟩
    rw [←hAn,←hab,Nat.mul_div_cancel_left B hApos]
  · rintro ⟨hA,hB⟩
    rw [hD]
    change A*B=N
    rw [hA,hB,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

/-- Fix the first block. Its complementary block can only have a
denominator in a finite explicit divisor menu, regardless of its size. -/
theorem complement_menu {u v N : ℕ} (hu : 0<u) (hv : 0<v) (hUV : u.Coprime v)
    (hD : D (u*v)=N) :
    ∃ d : ℕ, d∣sig u ∧ D v=(N/(N.gcd u))*d := by
  have hb := ((split_exact hu hv hUV).mp hD).2
  let d := (D v).gcd (sig u)
  have he : D v=(D v/d)*d := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  change D v/d=N/(N.gcd u) at hb
  rw [hb] at he
  exact ⟨d,Nat.gcd_dvd_right _ _,he⟩

#print axioms split_exact
#print axioms complement_menu
#print axioms odd_part_projection_any
#print axioms projection
#print axioms projection_factor
#print axioms odd_part_projection
end DenominatorProjection
