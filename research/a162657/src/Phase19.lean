import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Phase19
open Finset

def G (p A : ℕ) : ℕ := ∑ i ∈ range A, p^i
abbrev sig := ArithmeticFunction.sigma 1

theorem Gsucc (p A : ℕ) : G p (A+1) = G p A + p^A := by
  simp [G, Finset.sum_range_succ]

theorem Gadd (p A L : ℕ) : G p (A+L) = G p A + p^A * G p L := by
  unfold G
  rw [Finset.sum_range_add, Finset.mul_sum]
  simp only [pow_add]

theorem Gpos (p A : ℕ) (h : 0<A) : 0<G p A := by
  have h0 : (0:ℕ) ∈ range A := mem_range.mpr h
  have H := Finset.single_le_sum (f:=fun i : ℕ=>p^i) (fun i _=>Nat.zero_le _) h0
  simpa [G] using (show 0 < ∑ i ∈ range A, p^i from lt_of_lt_of_le (by simp) H)

theorem own_mod (p k : ℕ) (hp : 1<p) : G p (k+1)%p=1 := by
  induction k with
  | zero => simp [G,Nat.mod_eq_of_lt hp]
  | succ k ih =>
    rw [Gsucc, pow_succ, Nat.add_mod]
    simp [ih, Nat.mod_eq_of_lt hp]

theorem own_not_dvd {p A : ℕ} (hp : 1<p) (h : 0<A) : ¬p∣G p A := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A≠0)
  intro hh
  have hv := Nat.mod_eq_zero_of_dvd hh
  rw [own_mod _ _ hp] at hv
  omega

theorem next_quiet {p q A : ℕ} (hq : q.Prime) (hpq : ¬q∣p)
    (h : q∣G p A) : ¬ q∣G p (A+1) := by
  intro h'
  have hh := Nat.dvd_sub h' h
  rw [Gsucc, Nat.add_sub_cancel_left] at hh
  exact hpq (hq.dvd_of_dvd_pow hh)

theorem gpow {p : ℕ} (hp : p.Prime) (i : ℕ) : sig (p^i) = G p (i+1) :=
  ArithmeticFunction.sigma_one_apply_prime_pow hp

theorem sigmul {m n : ℕ} (h : m.Coprime n) : sig (m*n) = sig m * sig n :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

theorem den_of_coprime {U D : ℕ} (hD : 0<D) (h : D.Coprime U) :
    ((U:ℚ)/(D:ℚ)).den=D := by
  have he : mkRat (U:ℤ) D = (U:ℚ)/(D:ℚ) := by simp [Rat.mkRat_eq_div]
  rw [←he, Rat.den_mkRat]
  simp [Nat.ne_of_gt hD,h.gcd_eq_one]

theorem extract {p F : ℕ} (hp : p.Prime) (hF : F≠0) :
    ∃ v J : ℕ, F=p^v*J ∧ ¬ p∣J := by
  let v := F.factorization p
  let J := F/p^v
  have hv : p^v*J=F := Nat.ordProj_mul_ordCompl_eq_self F p
  refine ⟨v,J,hv.symm,?_⟩
  intro h
  obtain ⟨y,hy⟩ := h
  have hh : p^(v+1)∣F := by
    refine ⟨y,?_⟩
    rw [←hv,hy,pow_succ,Nat.mul_assoc]
  have hh' := (hp.pow_dvd_iff_le_factorization hF).mp hh
  change F.factorization p + 1 ≤ F.factorization p at hh'
  omega

theorem general_certificate {p q a b j t v H D U J : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q) (hpH : p.Coprime H)
    (hqH : q.Coprime H) (hH : 0<H) (_hD : 0<D)
    (hU : U.Coprime (p*q)) (hJ : J.Coprime (p*q))
    (hF : G q (b+t+1)=D * p^v * J)
    (hS : sig H * D = p^j * q^t * U * H)
    (ha : ¬ q ∣ G p (a+v+j+1)) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  let A := a+v+j
  let m := p^A * q^(b+t) * H
  let N := G p (A+1)*J*U
  let R := p^a*q^b
  have hp0 : 0<p := hp.pos
  have hq0 : 0<q := hq.pos
  have hm : 0<m := by unfold m; positivity
  have hR : 0<R := by unfold R; positivity
  have c1 : (p^A).Coprime (q^(b+t)) := (hpq.pow_left A).pow_right _
  have c2 : (p^A*q^(b+t)).Coprime H := (hpH.pow_left A).mul_left (hqH.pow_left _)
  have hs : sig m = G p (A+1) * G q (b+t+1) * sig H := by
    unfold m
    rw [sigmul c2,sigmul c1,gpow hp,gpow hq]
  have hc : sig m * R = N*m := by
    rw [hs,hF]
    unfold R N m A
    calc
      _ = (sig H*D)*(G p (a+v+j+1)*p^v*J*(p^a*q^b)) := by ring
      _ = _ := by rw [hS]; simp only [pow_add]; ring
  have hr : ((sig m:ℚ)/(m:ℚ))=(N:ℚ)/(R:ℚ) := by
    apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hR))).mpr
    exact_mod_cast hc
  have cpG : p.Coprime (G p (A+1)) := hp.coprime_iff_not_dvd.mpr
    (own_not_dvd hp.one_lt (by omega))
  have cqG : q.Coprime (G p (A+1)) := hq.coprime_iff_not_dvd.mpr ha
  have hpJ : p.Coprime J := (Nat.coprime_mul_iff_right.mp hJ).1.symm
  have hqJ : q.Coprime J := (Nat.coprime_mul_iff_right.mp hJ).2.symm
  have hpU : p.Coprime U := (Nat.coprime_mul_iff_right.mp hU).1.symm
  have hqU : q.Coprime U := (Nat.coprime_mul_iff_right.mp hU).2.symm
  have hN : R.Coprime N := by
    unfold R N
    exact (((cpG.mul_right hpJ).mul_right hpU).pow_left _).mul_left
      (((cqG.mul_right hqJ).mul_right hqU).pow_left _)
  exact ⟨m,hm,by rw [hr,den_of_coprime hR hN]⟩

#print axioms general_certificate

theorem period_funding {q d K C : ℕ} (h : C∣G q d) :
    C∣G q (d*K) := by
  induction K with
  | zero => simp [G]
  | succ k ih =>
    rw [Nat.mul_succ,Gadd]
    exact Nat.dvd_add ih (dvd_mul_of_dvd_right h _)

theorem extract_funded {p q L C : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hL : 0<L) (h : C∣G q L) :
    ∃ v J, G q L=C*p^v*J ∧ J.Coprime (p*q) := by
  obtain ⟨z,hz⟩ := h
  have hpos := Gpos q L hL
  have hz0 : z≠0 := by intro hz0; simp [hz,hz0] at hpos
  obtain ⟨v,J,he,hpJ⟩ := extract hp hz0
  have hG : G q L=C*p^v*J := by rw [hz,he]; ring
  have hqJ : ¬q∣J := by
    intro e
    exact own_not_dvd hq.one_lt hL (hG ▸ dvd_mul_of_dvd_right e _)
  exact ⟨v,J,hG,((hp.coprime_iff_not_dvd.mpr hpJ).symm).mul_right
    (hq.coprime_iff_not_dvd.mpr hqJ).symm⟩

theorem adjacent_phase {p q a b j t C D0 D1 K0 K1 U0 U1 H0 H1 : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (hF : C∣G q (b+t+1))
    (hC0 : C=D0*K0) (hC1 : C=D1*K1)
    (hK0 : K0.Coprime (p*q)) (hK1 : K1.Coprime (p*q))
    (hU0 : U0.Coprime (p*q)) (hU1 : U1.Coprime (p*q))
    (pH0 : p.Coprime H0) (pH1 : p.Coprime H1)
    (qH0 : q.Coprime H0) (qH1 : q.Coprime H1)
    (hH0 : 0<H0) (hH1 : 0<H1) (hD0 : 0<D0) (hD1 : 0<D1)
    (sH0 : sig H0*D0=p^j*q^t*U0*H0)
    (sH1 : sig H1*D1=p^(j+1)*q^t*U1*H1) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  obtain ⟨v,J,hGj,hJ⟩ := extract_funded hp hq (by omega : 0<b+t+1) hF
  have hpqn : ¬ q∣p := hq.coprime_iff_not_dvd.mp hpq.symm
  have hg0 : G q (b+t+1)=D0*p^v*(K0*J) := by rw [hGj,hC0]; ring
  have hg1 : G q (b+t+1)=D1*p^v*(K1*J) := by rw [hGj,hC1]; ring
  by_cases hc : q∣G p (a+v+j+1)
  · have e := next_quiet hq hpqn hc
    have e' : ¬q∣G p (a+v+(j+1)+1) := by
      simpa only [Nat.add_assoc] using e
    exact general_certificate hp hq hpq pH1 qH1 hH1 hD1 hU1 (hK1.mul_left hJ) hg1 sH1 e'
  · exact general_certificate hp hq hpq pH0 qH0 hH0 hD0 hU0 (hK0.mul_left hJ) hg0 sH0 hc

private theorem prime37 : Nat.Prime 37 := by decide
private theorem prime73 : Nat.Prime 73 := by decide
private theorem prime127 : Nat.Prime 127 := by decide
private theorem prime7 : Nat.Prime 7 := by decide

theorem sigprime {r : ℕ} (h : r.Prime) : sig r=r+1 := by
  simpa [G,Finset.sum_range_succ,Nat.add_comm] using gpow h 1

theorem sigbase : sig (2^8*37*73) = 511*38*74 := by
  rw [sigmul (by decide : (2^8*37).Coprime 73),sigmul (by decide : (2^8).Coprime 37),
    gpow Nat.prime_two 8, sigprime prime37,sigprime prime73]
  have h : G 2 9=511 := by decide
  rw [h]

set_option maxRecDepth 18000 in
theorem sigA : sig 87814912=183927296 := by
  calc
    sig 87814912 = sig ((2:ℕ)^8*37*73*127) := congrArg (fun z : ℕ=>sig z) (by decide)
    _ = _ := by
      rw [sigmul (by decide : (2^8*37*73).Coprime 127),sigbase,sigprime prime127]

set_option maxRecDepth 18000 in
theorem sigB : sig 4840192=11495456 := by
  calc
    sig 4840192 = sig ((2:ℕ)^8*37*73*7) := congrArg (fun z : ℕ=>sig z) (by decide)
    _ = _ := by
      rw [sigmul (by decide : (2^8*37*73).Coprime 7),sigbase,sigprime prime7]

theorem sigC : sig 24200960=68972736 := by
  change sig (4840192*5)=_
  rw [sigmul (by decide : (4840192:ℕ).Coprime 5),sigB,sigprime Nat.prime_five]

theorem cover6 (a b : ℕ) (h : 6∣b+2) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=3^a*19^b := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hq : Nat.Prime 19 := by decide
  have hF : 2540∣G 19 (b+1+1) := by
    obtain ⟨k,he⟩ := h
    have he' : b+1+1=6*k := by omega
    rw [he']
    exact period_funding (by decide : 2540∣G 19 6)
  exact adjacent_phase (j:=0) (t:=1) (C:=2540) (D0:=127) (D1:=20)
    (K0:=20) (K1:=127) (U0:=14) (U1:=1) (H0:=87814912) (H1:=24200960)
    hp hq (by decide) hF (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [sigA]; decide) (by rw [sigC]; decide)

theorem cover4 (a b : ℕ) (h : 4∣b+2) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=3^a*19^b := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hq : Nat.Prime 19 := by decide
  have hF : 40∣G 19 (b+1+1) := by
    obtain ⟨k,he⟩ := h
    have he' : b+1+1=4*k := by omega
    rw [he']
    exact period_funding (by decide : 40∣G 19 4)
  exact adjacent_phase (j:=0) (t:=1) (C:=40) (D0:=8) (D1:=20)
    (K0:=5) (K1:=2) (U0:=1) (U1:=1) (H0:=4840192) (H1:=24200960)
    hp hq (by decide) hF (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [sigB]; decide) (by rw [sigC]; decide)

#print axioms adjacent_phase
#print axioms cover6
#print axioms cover4

/-- The companion unit block may be used even when the source donor
takes a positive charge at q; the q row has already been shifted by t. -/
theorem moving_toggle {p q a b j t H T U : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (hTwo : (2:ℕ).Coprime (p*q))
    (hpH : p.Coprime H) (hqH : q.Coprime H)
    (hpT : p.Coprime T) (hqT : q.Coprime T)
    (hH : 0<H) (hT : 0<T) (hHT : H.Coprime T)
    (hU : U.Coprime (p*q))
    (hF : H∣G q (b+t+1))
    (hσ : sig H = p^j*q^t*(2*U))
    (hTσ : sig T*2 = p*T) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  have c0 : sig H*H=p^j*q^t*(2*U)*H := by rw [hσ]
  have c1 : sig (H*T)*H=p^(j+1)*q^t*U*(H*T) := by
    rw [sigmul hHT,hσ]
    calc
      _ = (sig T*2)*(p^j*q^t*U*H) := by ring
      _ = _ := by rw [hTσ,pow_succ]; ring
  apply adjacent_phase (j:=j) (C:=H) (D0:=H) (D1:=H) (K0:=1) (K1:=1)
    (U0:=2*U) (U1:=U) (H0:=H) (H1:=H*T) hp hq hpq hF
    (by simp) (by simp) (by simp) (by simp) (hTwo.mul_left hU) hU
    hpH (hpH.mul_right hpT) hqH (hqH.mul_right hqT)
    hH (Nat.mul_pos hH hT) hH hH c0 c1

private theorem pr151 : Nat.Prime 151 := by decide
set_option maxRecDepth 12000 in
private theorem pr911 : Nat.Prime 911 := by decide

theorem sigFive1 : sig 151=152 := sigprime pr151
theorem sigFive2 : sig 302=456 := by
  calc
    sig 302 = sig (2*151) := congrArg (fun z : ℕ => sig z) (by decide)
    _ = _ := by rw [sigmul (by decide : (2:ℕ).Coprime 151),sigprime Nat.prime_two,sigFive1]

theorem sigFive3 : sig 137561=138624 := by
  calc
    sig 137561=sig (151*911) := congrArg (fun z : ℕ => sig z) (by decide)
    _=_ := by rw [sigmul (by decide : (151:ℕ).Coprime 911),sigFive1,sigprime pr911]

theorem sigFive4 : sig 275122=415872 := by
  calc
    sig 275122=sig (2*137561) := congrArg (fun z : ℕ => sig z) (by decide)
    _=_ := by rw [sigmul (by decide : (2:ℕ).Coprime 137561),sigprime Nat.prime_two,sigFive3]

theorem cover5_shift1 (a b : ℕ) (h : 5∣b+2) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=3^a*19^b := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hq : Nat.Prime 19 := by decide
  have hF : 151∣G 19 (b+1+1) := by
    obtain ⟨k,he⟩ := h
    have he' : b+1+1=5*k := by omega
    rw [he']
    exact period_funding (by decide : 151∣G 19 5)
  exact adjacent_phase (j:=0) (t:=1) (C:=151) (D0:=151) (D1:=151)
    (K0:=1) (K1:=1) (U0:=8) (U1:=4) (H0:=151) (H1:=302)
    hp hq (by decide) hF (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [sigFive1]; decide) (by rw [sigFive2]; decide)

set_option maxRecDepth 12000 in
theorem cover5_shift2 (a b : ℕ) (h : 5∣b+3) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=3^a*19^b := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hq : Nat.Prime 19 := by decide
  have hF : 137561∣G 19 (b+2+1) := by
    obtain ⟨k,he⟩ := h
    have he' : b+2+1=5*k := by omega
    rw [he']
    exact period_funding (by decide : 137561∣G 19 5)
  exact adjacent_phase (j:=1) (t:=2) (C:=137561) (D0:=137561) (D1:=137561)
    (K0:=1) (K1:=1) (U0:=128) (U1:=64) (H0:=137561) (H1:=275122)
    hp hq (by decide) hF (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [sigFive3]; decide) (by rw [sigFive4]; decide)

#print axioms moving_toggle
#print axioms cover5_shift1
#print axioms cover5_shift2

theorem G5 (q : ℕ) : G q 5 = q^4+q^3+q^2+q+1 := by
  simp [G,Finset.sum_range_succ]
  ring

theorem G5mod3 (q : ℕ) : ¬ 3 ∣ G q 5 := by
  intro h
  have h0 := Nat.mod_eq_zero_of_dvd h
  rw [G5] at h0
  have h' : (q^4+q^3+q^2+q+1)%3 =
      ((q%3)^4+(q%3)^3+(q%3)^2+(q%3)+1)%3 := by
    simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
  rw [h'] at h0
  have hm : q%3<3 := Nat.mod_lt _ (by decide)
  have hcases : q%3=0 ∨ q%3=1 ∨ q%3=2 := by omega
  rcases hcases with hv|hv|hv <;> rw [hv] at h0 <;> norm_num at h0

theorem quintic_small_donor {q : ℕ} (hq : q.Prime) (hq5 : 5≤q) :
    ∃ r : ℕ, r.Prime ∧ r∣G q 5 ∧ ¬2∣r ∧ ¬3∣r ∧ ¬q∣r ∧ ¬q^2∣r+1 := by
  have hq1 := hq.one_lt
  have hq0 := hq.pos
  have hqOdd : q % 2 = 1 := by
    have h := hq.eq_two_or_odd
    rcases h with h|h
    · omega
    · exact h
  have h2G : ¬2∣G q 5 := by
    intro h
    have h0 := Nat.mod_eq_zero_of_dvd h
    rw [G5] at h0
    have h' : (q^4+q^3+q^2+q+1)%2 =
        ((q%2)^4+(q%2)^3+(q%2)^2+(q%2)+1)%2 := by
      simp only [Nat.add_mod,Nat.pow_mod,Nat.mod_mod]
    rw [h',hqOdd] at h0
    norm_num at h0
  let F := G q 5
  have hF0 : 0<F := Gpos _ _ (by decide)
  have hF1 : F≠1 := by
    dsimp [F]; rw [G5]
    omega
  have hqF : ¬q∣F := own_not_dvd hq1 (by decide)
  have finish (r : ℕ) (hr : r.Prime) (hrF : r∣F) (hrt : ¬q^2∣r+1) :
      ∃ r : ℕ, r.Prime ∧ r∣G q 5 ∧ ¬2∣r ∧ ¬3∣r ∧ ¬q∣r ∧ ¬q^2∣r+1 :=
    ⟨r,hr,hrF,fun h => h2G (h.trans hrF),fun h => G5mod3 q (h.trans hrF),
      fun h => hqF (h.trans hrF),hrt⟩
  by_cases hF : F.Prime
  · apply finish F hF (dvd_refl F)
    intro h
    have hd : q∣F+1 := (dvd_pow_self q (by decide : 2≠0)).trans h
    have hm := Nat.mod_eq_zero_of_dvd hd
    have hFmod : F%q=1 := own_mod q 4 hq1
    rw [Nat.add_mod,hFmod,Nat.mod_eq_of_lt hq1] at hm
    have hh : 1+1<q := by omega
    rw [Nat.mod_eq_of_lt hh] at hm
    omega
  · let r := F.minFac
    have hr : r.Prime := Nat.minFac_prime hF1
    have hrF : r∣F := Nat.minFac_dvd F
    have hsq : r^2≤F := Nat.minFac_sq_le_self hF0 hF
    apply finish r hr hrF
    intro h
    obtain ⟨k,hk⟩ := h
    have hrOdd : r % 2 = 1 := by
      have hnd : ¬2∣r := fun h => h2G (h.trans hrF)
      have hm : r%2≠0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
      omega
    have hkOdd : k%2=0 := by
      have h0 := congrArg (fun n : ℕ => n%2) hk
      simp only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod,hrOdd,hqOdd] at h0
      simpa using h0.symm
    have hk2 : 2≤k := by
      have hrp : 0<r := hr.pos
      by_cases h : k=0
      · simp [h] at hk
      · omega
    have hlow : 2*q^2 ≤ r+1 := by
      rw [hk,mul_comm 2]
      exact Nat.mul_le_mul_left _ hk2
    have hq2 : q^2 ≤ r := by
      have hp : 1≤q^2 := Nat.succ_le_of_lt (pow_pos hq0 2)
      omega
    have hterms : q^3+q^2+q+1 ≤ q^4 := by
      have h12 : 1≤q := by omega
      have h1 : q ≤ q^3 := by
        calc
          q = q*1 := by simp
          _ ≤ q*q^2 := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (pow_pos hq0 2))
          _ = _ := by ring
      have h2 : q^2 ≤ q^3 := by
        calc
          q^2 = q^2*1 := by simp
          _ ≤ q^2*q := Nat.mul_le_mul_left _ h12
          _ = _ := by ring
      calc
        _ ≤ 4*q^3 := by omega
        _ ≤ q*q^3 := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have hFbound : F ≤ 2*q^4 := by
      dsimp [F]
      rw [G5]
      omega
    have hqsmall : 3≤q^2 := by
      calc
        3 ≤ q := by omega
        _ ≤ q*q := by simpa using (Nat.mul_le_mul_left q (show 1≤q by omega))
        _ = _ := by ring
    have hfactor : 3*q^2 ≤ 2*r := by omega
    have hpw : (3*q^2)^2 ≤ (2*r)^2 := Nat.pow_le_pow_left hfactor 2
    have hpow : 9*q^4 ≤ 4*r^2 := by nlinarith only [hpw]
    have hq4 : 0<q^4 := by positivity
    omega

#print axioms quintic_small_donor

/-- Every prime q>3 has one of two adjacent 5-periodic exponent
families in which every power of 3 is allowed. -/
theorem quintic_uniform {q : ℕ} (hq : q.Prime) (hq5 : 5≤q) :
    ∃ t≤1, ∀ a b : ℕ, 5 ∣ b+t+1 →
      ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=3^a*q^b := by
  obtain ⟨r,hr,hrF,hr2,hr3,hrq,hrq2⟩ := quintic_small_donor hq hq5
  have hp : Nat.Prime 3 := Nat.prime_three
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hpq : (3:ℕ).Coprime q := by
    have hneq : (3:ℕ)≠q := by omega
    exact (Nat.coprime_primes hp hq).mpr hneq
  have hq2 : (q:ℕ).Coprime 2 := by
    have hneq : q≠2 := by omega
    exact (Nat.coprime_primes hq hp2).mpr hneq
  have h32 : (3:ℕ).Coprime 2 := by decide
  have heven : 2∣r+1 := by
    apply Nat.dvd_of_mod_eq_zero
    have hro : r%2=1 := by
      have hrno : r%2≠0 := fun hh => hr2 (Nat.dvd_of_mod_eq_zero hh)
      omega
    rw [Nat.add_mod,hro]
  obtain ⟨V,hV⟩ := heven
  have hV0 : V≠0 := by
    intro hv
    simp [hv] at hV
  obtain ⟨t,J,hJ,hJq⟩ := extract hq hV0
  have ht : t≤1 := by
    by_contra! hh
    apply hrq2
    rw [hV,hJ]
    have hd : q^2∣q^t := pow_dvd_pow _ (by omega)
    obtain ⟨K,hK⟩ := hd
    refine ⟨2*K*J,?_⟩
    rw [hK]; ring
  have hJ0 : J≠0 := by
    intro hk
    exact hJq (by simp [hk])
  obtain ⟨j,U,hU,hU3⟩ := extract hp hJ0
  have hUq : ¬q∣U := by
    intro h
    exact hJq (hU.symm ▸ dvd_mul_of_dvd_right h _)
  have hUc : U.Coprime (3*q) :=
    ((hp.coprime_iff_not_dvd.mpr hU3).symm).mul_right
      ((hq.coprime_iff_not_dvd.mpr hUq).symm)
  refine ⟨t,ht,fun a b h => ?_⟩
  have hFunding : r∣G q (b+t+1) := by
    obtain ⟨k,hk⟩ := h
    rw [hk]
    exact period_funding hrF
  apply moving_toggle (j:=j) (H:=r) (T:=2) (U:=U)
    hp hq hpq (h32.symm.mul_right hq2.symm)
    (hp.coprime_iff_not_dvd.mpr hr3) (hq.coprime_iff_not_dvd.mpr hrq)
    h32 hq2 hr.pos (by decide)
    (hp2.coprime_iff_not_dvd.mpr hr2).symm hUc hFunding
  · rw [sigprime hr,hV,hJ,hU]
    ring
  · decide

#print axioms quintic_uniform

theorem G19mod3 (k : ℕ) : G 19 k % 3 = k % 3 := by
  induction k with
  | zero => simp [G]
  | succ k ih =>
    rw [Gsucc, Nat.add_mod, ih, Nat.pow_mod]
    norm_num

theorem exact19_base {a b : ℕ} (hb : ¬3 ∣ G 19 (b+1)) (ha : ¬19 ∣ G 3 (a+1)) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=3^a*19^b := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hq : Nat.Prime 19 := by decide
  have hqF : ¬19∣G 19 (b+1) := own_not_dvd hq.one_lt (by omega)
  have hJ : (G 19 (b+1)).Coprime (3*19) :=
    (hp.coprime_iff_not_dvd.mpr hb).symm.mul_right (hq.coprime_iff_not_dvd.mpr hqF).symm
  exact general_certificate (j:=0) (t:=0) (v:=0) (H:=1) (D:=1) (U:=1) (J:=G 19 (b+1))
    hp hq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hJ
    (by simp) (by decide) (by simpa using ha)

theorem exact19_shift {a b : ℕ} (he : 2∣b+2) (hb : ¬3 ∣ G 19 (b+2))
    (ha : ¬19 ∣ G 3 (a+2)) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=3^a*19^b := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hq : Nat.Prime 19 := by decide
  have hF : 20∣G 19 (b+1+1) := by
    obtain ⟨k,hk⟩ := he
    have hk' : b+1+1=2*k := by omega
    rw [hk']
    exact period_funding (by decide : 20∣G 19 2)
  obtain ⟨J,hJ⟩ := hF
  have hqF : ¬19∣G 19 (b+1+1) := own_not_dvd hq.one_lt (by omega)
  have hJ3 : ¬3∣J := by
    intro hd
    apply hb
    change 3∣G 19 (b+1+1)
    rw [hJ]
    exact dvd_mul_of_dvd_right hd _
  have hJ19 : ¬19∣J := by
    intro hd
    apply hqF
    rw [hJ]
    exact dvd_mul_of_dvd_right hd _
  have hJc : J.Coprime (3*19) :=
    (hp.coprime_iff_not_dvd.mpr hJ3).symm.mul_right (hq.coprime_iff_not_dvd.mpr hJ19).symm
  exact general_certificate (j:=1) (t:=1) (v:=0) (H:=24200960) (D:=20) (U:=1) (J:=J)
    hp hq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hJc
    (by simpa using hJ) (by rw [sigC]; decide)
    (by convert ha using 1)

theorem exact19_even {a b : ℕ} (h : 2∣b+1) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=3^a*19^b := by
  have hF : 5∣G 19 (b+0+1) := by
    obtain ⟨k,hk⟩ := h
    rw [Nat.add_zero,hk]
    exact period_funding (by decide : 5∣G 19 2)
  exact moving_toggle (q:=19) (t:=0) (j:=1) (H:=5) (T:=2) (U:=1)
    Nat.prime_three (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hF (sigprime Nat.prime_five) (by decide)

theorem exact19_three {a b : ℕ} (h : 3∣b+1) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=3^a*19^b := by
  have hF : 127∣G 19 (b+0+1) := by
    obtain ⟨k,hk⟩ := h
    rw [Nat.add_zero,hk]
    exact period_funding (by decide : 127∣G 19 3)
  exact moving_toggle (q:=19) (t:=0) (j:=0) (H:=127) (T:=2) (U:=64)
    Nat.prime_three (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hF (sigprime (by decide : Nat.Prime 127)) (by decide)

theorem full_pair_3_19 (a b : ℕ) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=3^a*19^b := by
  by_cases he : 2∣b+1
  · exact exact19_even he
  by_cases h3 : 3∣b+1
  · exact exact19_three h3
  by_cases h1 : (b+1)%3=1
  · have h0 : ¬3 ∣ G 19 (b+1) := by
      intro hh
      have hh' := Nat.mod_eq_zero_of_dvd hh
      rw [G19mod3,h1] at hh'
      omega
    by_cases ha : 19∣G 3 (a+1)
    · have h2 : ¬3 ∣ G 19 (b+2) := by
        intro hh
        have hh' := Nat.mod_eq_zero_of_dvd hh
        rw [G19mod3] at hh'
        omega
      have ha' : ¬19 ∣ G 3 (a+2) := next_quiet (by decide : Nat.Prime 19) (by decide) ha
      exact exact19_shift (by omega) h2 ha'
    · exact exact19_base h0 ha
  · apply cover6 a b
    omega

#print axioms full_pair_3_19

theorem G3 (q : ℕ) : G q 3 = q^2+q+1 := by
  simp [G,Finset.sum_range_succ]
  ring

theorem G3mod9 (q : ℕ) : ¬9∣G q 3 := by
  intro h
  have hm := Nat.mod_eq_zero_of_dvd h
  rw [G3] at hm
  have h' : (q^2+q+1)%9 = ((q%9)^2+q%9+1)%9 := by
    simp only [Nat.add_mod,Nat.pow_mod,Nat.mod_mod]
  rw [h'] at hm
  have hb := Nat.mod_lt q (by decide : 0<9)
  have hc : q%9=0 ∨ q%9=1 ∨ q%9=2 ∨ q%9=3 ∨ q%9=4 ∨ q%9=5 ∨
      q%9=6 ∨ q%9=7 ∨ q%9=8 := by omega
  rcases hc with hh|hh|hh|hh|hh|hh|hh|hh|hh <;> rw [hh] at hm <;> norm_num at hm

theorem G3mod5 (q : ℕ) : ¬5∣G q 3 := by
  intro h
  have hm := Nat.mod_eq_zero_of_dvd h
  rw [G3] at hm
  have h' : (q^2+q+1)%5 = ((q%5)^2+q%5+1)%5 := by
    simp only [Nat.add_mod,Nat.pow_mod,Nat.mod_mod]
  rw [h'] at hm
  have hb := Nat.mod_lt q (by decide : 0<5)
  have hc : q%5=0 ∨ q%5=1 ∨ q%5=2 ∨ q%5=3 ∨ q%5=4 := by omega
  rcases hc with hh|hh|hh|hh|hh <;> rw [hh] at hm <;> norm_num at hm

theorem odd_donor_qneutral_of_square {q r : ℕ} (hq : q.Prime) (hq5 : 5≤q)
    (hro : r%2=1) (hrs : r^2≤G q 3) : ¬q∣r+1 := by
  intro h
  obtain ⟨z,hz⟩ := h
  have hodd : q%2=1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have hz0 : z%2=0 := by
    have hm := congrArg (fun k : ℕ => k%2) hz
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,hro,hodd] at hm
    simpa using hm.symm
  have hz2 : 2≤z := by
    by_cases h : z=0
    · simp [h] at hz
    · omega
  have hl : 2*q≤r+1 := by
    rw [hz,mul_comm 2]
    exact Nat.mul_le_mul_left q hz2
  have hs : 3*q≤2*r := by omega
  have hs2 := Nat.pow_le_pow_left hs 2
  have hs3 : 9*q^2 ≤ 4*r^2 := by nlinarith only [hs2]
  rw [G3] at hrs
  have hqq : q+1≤q^2 := by
    have hh : 2*q≤q^2 := by
      rw [pow_two,mul_comm 2]
      exact Nat.mul_le_mul_left q (by omega)
    omega
  omega

theorem ternary_neutral_donor {q : ℕ} (hq : q.Prime) (hq5 : 5≤q) :
    ∃ r : ℕ, r.Prime ∧ r∣G q 3 ∧ ¬2∣r ∧ ¬3∣r ∧ ¬q∣r ∧ ¬q∣r+1 := by
  have hq1 := hq.one_lt
  have hodd : q%2=1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  let F := G q 3
  have hf : 0<F := Gpos _ _ (by decide)
  have Fmod : F%q=1 := own_mod q 2 hq1
  have hqF : ¬q∣F := own_not_dvd hq1 (by decide)
  have h2F : ¬2∣F := by
    intro h
    have hm := Nat.mod_eq_zero_of_dvd h
    dsimp [F] at hm
    rw [G3] at hm
    have h' : (q^2+q+1)%2 = ((q%2)^2+q%2+1)%2 := by
      simp only [Nat.add_mod,Nat.pow_mod,Nat.mod_mod]
    rw [h',hodd] at hm
    norm_num at hm
  obtain ⟨v,J,hJ,hJ3⟩ := extract Nat.prime_three (Nat.ne_of_gt hf)
  have hv : v≤1 := by
    by_contra! hh
    have hd : (3:ℕ)^2∣3^v := pow_dvd_pow _ (by omega)
    apply G3mod9 q
    change 3^2∣F
    rw [hJ]
    exact dvd_mul_of_dvd_left hd _
  have hvc : v=0 ∨ v=1 := by omega
  have hpow : (3:ℕ)^v=1 ∨ (3:ℕ)^v=3 := by
    rcases hvc with h|h <;> simp [h]
  have hJbig : 1<J := by
    have hh : 3<F := by
      dsimp [F]; rw [G3]
      omega
    rw [hJ] at hh
    rcases hpow with he|he <;> rw [he] at hh <;> omega
  have hJF : J∣F := by
    refine ⟨3^v,?_⟩
    rw [hJ,mul_comm J]
  have finish (r : ℕ) (hr : r.Prime) (hrJ : r∣J) (hrN : ¬q∣r+1) :
      ∃ r : ℕ, r.Prime ∧ r∣G q 3 ∧ ¬2∣r ∧ ¬3∣r ∧ ¬q∣r ∧ ¬q∣r+1 :=
    ⟨r,hr,hrJ.trans hJF,fun h => h2F (h.trans (hrJ.trans hJF)),fun h => hJ3 (h.trans hrJ),
      fun h => hqF (h.trans (hrJ.trans hJF)),hrN⟩
  by_cases hprime : J.Prime
  · apply finish J hprime (dvd_refl J)
    intro h
    have hd := dvd_mul_of_dvd_right h (3^v)
    rw [mul_add,←hJ,mul_one] at hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod,Fmod] at hm
    have h1 : (1+1)%q=2 := Nat.mod_eq_of_lt (by omega)
    have h3 : (1+3)%q=4 := Nat.mod_eq_of_lt (by omega)
    rcases hpow with h'|h'
    · rw [h',Nat.mod_eq_of_lt hq1,h1] at hm
      omega
    · have hq3 : 3<q := by omega
      rw [h',Nat.mod_eq_of_lt hq3,h3] at hm
      omega
  · let r := J.minFac
    have hr := Nat.minFac_prime (by omega : J≠1)
    have hrJ := Nat.minFac_dvd J
    have hsq : r^2≤J := Nat.minFac_sq_le_self (by omega) hprime
    have hJle := Nat.le_of_dvd hf hJF
    have hro : r%2=1 := by
      rcases hr.eq_two_or_odd with he|he
      · exact False.elim (h2F (he ▸ hrJ.trans hJF))
      · exact he
    exact finish r hr hrJ (odd_donor_qneutral_of_square hq hq5 hro (le_trans hsq hJle))

#print axioms ternary_neutral_donor

/-- A neutral odd prime works with any coprime companion of abundancy p/2. -/
theorem neutral_prime_cover {p q r a b T : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (hTwo : (2:ℕ).Coprime (p*q)) (hr : r.Prime) (hr2 : ¬2∣r)
    (hpr : ¬p∣r) (hqr : ¬q∣r) (hqr1 : ¬q∣r+1)
    (hpT : p.Coprime T) (hqT : q.Coprime T)
    (hT : 0<T) (hrT : r.Coprime T)
    (hF : r∣G q (b+1)) (hTσ : sig T*2=p*T) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  have heven : 2∣r+1 := by
    apply Nat.dvd_of_mod_eq_zero
    have hro : r%2=1 := by
      have hrno : r%2≠0 := fun h => hr2 (Nat.dvd_of_mod_eq_zero h)
      omega
    rw [Nat.add_mod,hro]
  obtain ⟨V,hV⟩ := heven
  have hV0 : V≠0 := by
    intro h
    simp [h] at hV
  obtain ⟨j,U,hU,hnp⟩ := extract hp hV0
  have hnq : ¬q∣U := by
    intro h
    apply hqr1
    rw [hV,hU]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
  have hUc : U.Coprime (p*q) :=
    (hp.coprime_iff_not_dvd.mpr hnp).symm.mul_right (hq.coprime_iff_not_dvd.mpr hnq).symm
  apply moving_toggle (t:=0) (j:=j) (H:=r) (T:=T) (U:=U)
    hp hq hpq hTwo (hp.coprime_iff_not_dvd.mpr hpr)
    (hq.coprime_iff_not_dvd.mpr hqr) hpT hqT hr.pos hT hrT hUc (by simpa using hF)
  · rw [sigprime hr,hV,hU]
    ring
  · exact hTσ

theorem ternary_cover_3 {q a b : ℕ} (hq : q.Prime) (hq5 : 5≤q) (hb : 3∣b+1) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=3^a*q^b := by
  have hp := Nat.prime_three
  have hp2 := Nat.prime_two
  obtain ⟨r,hr,hrF,hr2,hr3,hrq,hrq1⟩ := ternary_neutral_donor hq hq5
  have hq2 := (Nat.coprime_primes hq hp2).mpr (by omega)
  have hpq := (Nat.coprime_primes hp hq).mpr (by omega)
  have hF : r∣G q (b+1) := by
    obtain ⟨k,hk⟩ := hb
    rw [hk]
    exact period_funding hrF
  exact neutral_prime_cover (T:=2) hp hq hpq ((by decide : (2:ℕ).Coprime 3).mul_right hq2.symm)
    hr hr2 hr3 hrq hrq1 (by decide) hq2 (by decide)
    (hp2.coprime_iff_not_dvd.mpr hr2).symm hF (by decide)

theorem sig24 : sig 24=60 := by
  change sig (2^3*3)=_
  rw [sigmul (by decide : ((2:ℕ)^3).Coprime 3),gpow Nat.prime_two,sigprime Nat.prime_three]
  decide

theorem ternary_cover_5 {q a b : ℕ} (hq : q.Prime) (hq7 : 7≤q) (hb : 3∣b+1) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=5^a*q^b := by
  have hp := Nat.prime_five
  have hp3 := Nat.prime_three
  have hp2 := Nat.prime_two
  obtain ⟨r,hr,hrF,hr2,hr3,hrq,hrq1⟩ := ternary_neutral_donor hq (by omega)
  have hq2 := (Nat.coprime_primes hq hp2).mpr (by omega)
  have hq3 := (Nat.coprime_primes hq hp3).mpr (by omega)
  have hpq := (Nat.coprime_primes hp hq).mpr (by omega)
  have hpR : ¬5∣r := fun h => G3mod5 q (h.trans hrF)
  have hr24 : r.Coprime 24 :=
    (((hp2.coprime_iff_not_dvd.mpr hr2).symm).pow_right 3).mul_right
      (hp3.coprime_iff_not_dvd.mpr hr3).symm
  have hq24 : q.Coprime 24 := (hq2.pow_right 3).mul_right hq3
  have hF : r∣G q (b+1) := by
    obtain ⟨k,hk⟩ := hb
    rw [hk]
    exact period_funding hrF
  exact neutral_prime_cover (T:=24) hp hq hpq ((by decide : (2:ℕ).Coprime 5).mul_right hq2.symm)
    hr hr2 hpR hrq hrq1 (by decide) hq24 (by decide)
    hr24 hF (by rw [sig24])

#print axioms ternary_cover_3
#print axioms ternary_cover_5

theorem G5mod25 (q : ℕ) : ¬25∣G q 5 := by
  intro h
  have h0 := Nat.mod_eq_zero_of_dvd h
  rw [G5] at h0
  have h' : (q^4+q^3+q^2+q+1)%25 =
      ((q%25)^4+(q%25)^3+(q%25)^2+(q%25)+1)%25 := by
    simp only [Nat.add_mod,Nat.pow_mod,Nat.mod_mod]
  rw [h'] at h0
  have ht : ∀ k : Fin 25, (k.val^4+k.val^3+k.val^2+k.val+1)%25 ≠ 0 := by decide
  exact ht ⟨q%25,Nat.mod_lt _ (by decide)⟩ h0

theorem quintic_size_bound {q r : ℕ} (hq : q.Prime) (hq5 : 5≤q)
    (hro : r%2=1) (hsq : r^2≤G q 5) : ¬q^2∣r+1 := by
  intro h
  obtain ⟨k,hk⟩ := h
  have hq0 := hq.pos
  have hqOdd : q%2=1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have hkEven : k%2=0 := by
    have h0 := congrArg (fun n : ℕ => n%2) hk
    simp only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod,hro,hqOdd] at h0
    simpa using h0.symm
  have hk2 : 2≤k := by
    by_cases h : k=0
    · simp [h] at hk
    · omega
  have hlow : 2*q^2 ≤ r+1 := by
    rw [hk,mul_comm 2]
    exact Nat.mul_le_mul_left _ hk2
  have hterms : q^3+q^2+q+1 ≤ q^4 := by
    have h12 : 1≤q := by omega
    have h1 : q ≤ q^3 := by
      calc
        q = q*1 := by simp
        _ ≤ q*q^2 := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (pow_pos hq0 2))
        _ = _ := by ring
    have h2 : q^2 ≤ q^3 := by
      calc
        q^2 = q^2*1 := by simp
        _ ≤ q^2*q := Nat.mul_le_mul_left _ h12
        _ = _ := by ring
    calc
      _ ≤ 4*q^3 := by omega
      _ ≤ q*q^3 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hFbound : G q 5 ≤ 2*q^4 := by
    rw [G5]
    omega
  have hqsmall : 3≤q^2 := by
    calc
      3 ≤ q := by omega
      _ ≤ q*q := by simpa using (Nat.mul_le_mul_left q (show 1≤q by omega))
      _ = _ := by ring
  have hfactor : 3*q^2 ≤ 2*r := by omega
  have hpw : (3*q^2)^2 ≤ (2*r)^2 := Nat.pow_le_pow_left hfactor 2
  have hpow : 9*q^4 ≤ 4*r^2 := by nlinarith only [hpw]
  have hq4 : 0<q^4 := by positivity
  omega

theorem quintic_small_donor_5 {q : ℕ} (hq : q.Prime) (hq7 : 7≤q) :
    ∃ r : ℕ, r.Prime ∧ r∣G q 5 ∧ ¬2∣r ∧ ¬3∣r ∧ ¬5∣r ∧ ¬q∣r ∧ ¬q^2∣r+1 := by
  have hq1 := hq.one_lt
  have hodd : q%2=1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  let F := G q 5
  have hf : 0<F := Gpos _ _ (by decide)
  have Fmod : F%q=1 := own_mod q 4 hq1
  have hqF : ¬q∣F := own_not_dvd hq1 (by decide)
  have h2F : ¬2∣F := by
    intro h
    have hm := Nat.mod_eq_zero_of_dvd h
    dsimp [F] at hm
    rw [G5] at hm
    have h' : (q^4+q^3+q^2+q+1)%2 = ((q%2)^4+(q%2)^3+(q%2)^2+q%2+1)%2 := by
      simp only [Nat.add_mod,Nat.pow_mod,Nat.mod_mod]
    rw [h',hodd] at hm
    norm_num at hm
  obtain ⟨v,J,hJ,hJ5⟩ := extract Nat.prime_five (Nat.ne_of_gt hf)
  have hv : v≤1 := by
    by_contra! hh
    have hd : (5:ℕ)^2∣5^v := pow_dvd_pow _ (by omega)
    apply G5mod25 q
    change 5^2∣F
    rw [hJ]
    exact dvd_mul_of_dvd_left hd _
  have hvc : v=0 ∨ v=1 := by omega
  have hpow : (5:ℕ)^v=1 ∨ (5:ℕ)^v=5 := by
    rcases hvc with h|h <;> simp [h]
  have hJbig : 1<J := by
    have hh : 5<F := by
      dsimp [F]; rw [G5]
      omega
    rw [hJ] at hh
    rcases hpow with he|he <;> rw [he] at hh <;> omega
  have hJF : J∣F := by
    refine ⟨5^v,?_⟩
    rw [hJ,mul_comm J]
  have finish (r : ℕ) (hr : r.Prime) (hrJ : r∣J) (hrN : ¬q^2∣r+1) :
      ∃ r : ℕ, r.Prime ∧ r∣G q 5 ∧ ¬2∣r ∧ ¬3∣r ∧ ¬5∣r ∧ ¬q∣r ∧ ¬q^2∣r+1 :=
    ⟨r,hr,hrJ.trans hJF,fun h => h2F (h.trans (hrJ.trans hJF)),
      fun h => G5mod3 q (h.trans (hrJ.trans hJF)),fun h => hJ5 (h.trans hrJ),
      fun h => hqF (h.trans (hrJ.trans hJF)),hrN⟩
  by_cases hprime : J.Prime
  · apply finish J hprime (dvd_refl J)
    intro h
    have hh : q∣J+1 := (dvd_pow_self q (by decide : 2≠0)).trans h
    have hd := dvd_mul_of_dvd_right hh (5^v)
    rw [mul_add,←hJ,mul_one] at hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod,Fmod] at hm
    have h1 : (1+1)%q=2 := Nat.mod_eq_of_lt (by omega)
    have h5 : (1+5)%q=6 := Nat.mod_eq_of_lt (by omega)
    rcases hpow with h'|h'
    · rw [h',Nat.mod_eq_of_lt hq1,h1] at hm
      omega
    · have hq5 : 5<q := by omega
      rw [h',Nat.mod_eq_of_lt hq5,h5] at hm
      omega
  · let r := J.minFac
    have hr := Nat.minFac_prime (by omega : J≠1)
    have hrJ := Nat.minFac_dvd J
    have hsq : r^2≤J := Nat.minFac_sq_le_self (by omega) hprime
    have hJle := Nat.le_of_dvd hf hJF
    have hro : r%2=1 := by
      rcases hr.eq_two_or_odd with he|he
      · exact False.elim (h2F (he ▸ hrJ.trans hJF))
      · exact he
    exact finish r hr hrJ (quintic_size_bound hq (by omega) hro (le_trans hsq hJle))

#print axioms quintic_small_donor_5

theorem quintic_uniform_5 {q : ℕ} (hq : q.Prime) (hq7 : 7≤q) :
    ∃ t≤1, ∀ a b : ℕ, 5 ∣ b+t+1 →
      ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=5^a*q^b := by
  obtain ⟨r,hr,hrF,hr2,hr3,hr5,hrq,hrq2⟩ := quintic_small_donor_5 hq hq7
  have hp : Nat.Prime 5 := Nat.prime_five
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hpq : (5:ℕ).Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  have hq2 : q.Coprime 2 := (Nat.coprime_primes hq hp2).mpr (by omega)
  have hq3 : q.Coprime 3 := (Nat.coprime_primes hq hp3).mpr (by omega)
  have h52 : (5:ℕ).Coprime 2 := by decide
  have hr24 : r.Coprime 24 :=
    (((hp2.coprime_iff_not_dvd.mpr hr2).symm).pow_right 3).mul_right
      (hp3.coprime_iff_not_dvd.mpr hr3).symm
  have hq24 : q.Coprime 24 := (hq2.pow_right 3).mul_right hq3
  have heven : 2∣r+1 := by
    apply Nat.dvd_of_mod_eq_zero
    have hro : r%2=1 := by
      have hrno : r%2≠0 := fun hh => hr2 (Nat.dvd_of_mod_eq_zero hh)
      omega
    rw [Nat.add_mod,hro]
  obtain ⟨V,hV⟩ := heven
  have hV0 : V≠0 := by
    intro hv
    simp [hv] at hV
  obtain ⟨t,J,hJ,hJq⟩ := extract hq hV0
  have ht : t≤1 := by
    by_contra! hh
    apply hrq2
    rw [hV,hJ]
    have hd : q^2∣q^t := pow_dvd_pow _ (by omega)
    obtain ⟨K,hK⟩ := hd
    refine ⟨2*K*J,?_⟩
    rw [hK]; ring
  have hJ0 : J≠0 := by
    intro hk
    exact hJq (by simp [hk])
  obtain ⟨j,U,hU,hU5⟩ := extract hp hJ0
  have hUq : ¬q∣U := by
    intro h
    exact hJq (hU.symm ▸ dvd_mul_of_dvd_right h _)
  have hUc : U.Coprime (5*q) :=
    ((hp.coprime_iff_not_dvd.mpr hU5).symm).mul_right
      ((hq.coprime_iff_not_dvd.mpr hUq).symm)
  refine ⟨t,ht,fun a b h => ?_⟩
  have hFunding : r∣G q (b+t+1) := by
    obtain ⟨k,hk⟩ := h
    rw [hk]
    exact period_funding hrF
  apply moving_toggle (j:=j) (H:=r) (T:=24) (U:=U)
    hp hq hpq (h52.symm.mul_right hq2.symm)
    (hp.coprime_iff_not_dvd.mpr hr5) (hq.coprime_iff_not_dvd.mpr hrq)
    (by decide) hq24 hr.pos (by decide) hr24 hUc hFunding
  · rw [sigprime hr,hV,hJ,hU]
    ring
  · rw [sig24]

#print axioms quintic_uniform_5

/-- Two funded helpers can use different q-row lengths. It is the difference
of the *total* p corrections, including the source quotients, that matters. -/
theorem separated_phases {p q a b j0 j1 t0 t1 v0 v1
    H0 H1 D0 D1 U0 U1 J0 J1 delta : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (pH0 : p.Coprime H0) (pH1 : p.Coprime H1)
    (qH0 : q.Coprime H0) (qH1 : q.Coprime H1)
    (hH0 : 0<H0) (hH1 : 0<H1) (hD0 : 0<D0) (hD1 : 0<D1)
    (hU0 : U0.Coprime (p*q)) (hU1 : U1.Coprime (p*q))
    (hJ0 : J0.Coprime (p*q)) (hJ1 : J1.Coprime (p*q))
    (hF0 : G q (b+t0+1)=D0*p^v0*J0)
    (hF1 : G q (b+t1+1)=D1*p^v1*J1)
    (sH0 : sig H0*D0=p^j0*q^t0*U0*H0)
    (sH1 : sig H1*D1=p^j1*q^t1*U1*H1)
    (hgap : v1+j1=v0+j0+delta) (hd : ¬q∣G p delta) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  by_cases hc : q∣G p (a+v0+j0+1)
  · have e : ¬ q∣G p (a+v1+j1+1) := by
      intro he
      have hplus : a+v1+j1+1=(a+v0+j0+1)+delta := by omega
      rw [hplus,Gadd] at he
      have hh := Nat.dvd_sub he hc
      rw [Nat.add_sub_cancel_left] at hh
      rcases hq.dvd_mul.mp hh with h|h
      · exact (hq.coprime_iff_not_dvd.mp hpq.symm) (hq.dvd_of_dvd_pow h)
      · exact hd h
    exact general_certificate hp hq hpq pH1 qH1 hH1 hD1 hU1 hJ1 hF1 sH1 e
  · exact general_certificate hp hq hpq pH0 qH0 hH0 hD0 hU0 hJ0 hF0 sH0 hc

/-- The fixed-pair theorem in Left to Solve's explicit divisor-sum notation. -/
theorem full_pair_3_19_divisors (a b : ℕ) :
    ∃ m : ℕ, 0<m ∧ (((∑ d ∈ m.divisors, d : ℕ):ℚ)/(m:ℚ)).den=3^a*19^b := by
  simpa only [ArithmeticFunction.sigma_one_apply] using full_pair_3_19 a b

#print axioms separated_phases
#print axioms full_pair_3_19_divisors

theorem binary_neutral_donor {q : ℕ} (hq : q.Prime) (hq5 : 5≤q)
    (hn : ¬ ∃ e : ℕ, q+1=2^e) :
    ∃ r : ℕ, r.Prime ∧ r∣q+1 ∧ ¬2∣r ∧ ¬q∣r ∧ ¬q∣r+1 := by
  have hqo : q%2=1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have hqe : 2∣q+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,hqo]
  obtain ⟨e,J,hJ,hJ2⟩ := extract Nat.prime_two (show q+1≠0 by omega)
  have hJ1 : J≠1 := by
    intro h
    apply hn
    exact ⟨e,by simpa [h] using hJ⟩
  have he : 0<e := by
    by_contra! h
    have h0 : e=0 := by omega
    simp [h0] at hJ
    exact hJ2 (hJ ▸ hqe)
  let r := J.minFac
  have hr : r.Prime := Nat.minFac_prime hJ1
  have hrJ : r∣J := Nat.minFac_dvd J
  have hr2 : ¬2∣r := fun h => hJ2 (h.trans hrJ)
  have hrDv : r∣q+1 := by
    rw [hJ]
    exact dvd_mul_of_dvd_right hrJ _
  have hJ0 : 0<J := by
    by_contra! hh
    have h0 : J=0 := by omega
    simp [h0] at hJ
  have hrLe := Nat.le_of_dvd hJ0 hrJ
  have hpow : 2≤(2:ℕ)^e := by
    have hh : (2:ℕ)^1≤2^e := Nat.pow_le_pow_right (by decide) he
    simpa using hh
  have hb : 2*r ≤ q+1 := by
    rw [hJ]
    exact Nat.mul_le_mul hpow hrLe
  have hsmall : r+1<q := by omega
  exact ⟨r,hr,hrDv,hr2,by intro h; have := Nat.le_of_dvd hr.pos h; omega,
    by intro h; have := Nat.le_of_dvd (show 0<r+1 by omega) h; omega⟩

theorem binary_cover_3 {q a b : ℕ} (hq : q.Prime) (hq5 : 5≤q)
    (hq3 : ¬3∣q+1) (hn : ¬ ∃ e : ℕ, q+1=2^e) (hb : 2∣b+1) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=3^a*q^b := by
  have hp := Nat.prime_three
  have hp2 := Nat.prime_two
  have hq2 := (Nat.coprime_primes hq hp2).mpr (by omega)
  have hpq := (Nat.coprime_primes hp hq).mpr (by omega)
  obtain ⟨r,hr,hrF,hr2,hrq,hrq1⟩ := binary_neutral_donor hq hq5 hn
  have hrG : r∣G q 2 := by simpa [G,Finset.sum_range_succ,Nat.add_comm] using hrF
  have hF : r∣G q (b+1) := by
    obtain ⟨k,hk⟩ := hb
    rw [hk]
    exact period_funding hrG
  exact neutral_prime_cover (T:=2) hp hq hpq ((by decide : (2:ℕ).Coprime 3).mul_right hq2.symm)
    hr hr2 (fun h => hq3 (h.trans hrF)) hrq hrq1 (by decide) hq2 (by decide)
    (hp2.coprime_iff_not_dvd.mpr hr2).symm hF (by decide)

#print axioms binary_cover_3

theorem moving_toggle_strip {p q H T L t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q) (hTwo : (2:ℕ).Coprime (p*q))
    (hpH : p.Coprime H) (hqH : q.Coprime H)
    (hpT : p.Coprime T) (hqT : q.Coprime T)
    (hH : 0<H) (hT : 0<T) (hHT : H.Coprime T)
    (hFunding : H∣G q L) (hTsig : sig T*2=p*T)
    (ht : (2*q^t)∣sig H) (ht' : ¬q^(t+1)∣sig H) :
    ∀ a b : ℕ, L∣b+t+1 →
      ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  obtain ⟨V,hV⟩ := ht
  have hv0 : V≠0 := by
    intro h
    apply ht'
    rw [hV,h,mul_zero]
    exact dvd_zero _
  have hvq : ¬q∣V := by
    intro h
    obtain ⟨W,hW⟩ := h
    apply ht'
    refine ⟨2*W,?_⟩
    rw [hV,hW,pow_succ]
    ring
  obtain ⟨j,U,hU,hUp⟩ := extract hp hv0
  have hUq : ¬q∣U := by
    intro h
    apply hvq
    rw [hU]
    exact dvd_mul_of_dvd_right h _
  have hUc : U.Coprime (p*q) :=
    ((hp.coprime_iff_not_dvd.mpr hUp).symm).mul_right
      ((hq.coprime_iff_not_dvd.mpr hUq).symm)
  intro a b hL
  have hF : H∣G q (b+t+1) := by
    obtain ⟨k,hk⟩ := hL
    rw [hk]
    exact period_funding hFunding
  exact moving_toggle (j:=j) hp hq hpq hTwo hpH hqH hpT hqT hH hT hHT hUc hF
    (by rw [hV,hU]; ring) hTsig

/-- The exact short-source shift of an odd prime donor can be read
from the q part of r+1. This applies with any available companion. -/
theorem prime_donor_strip {p q r T L : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q) (hTwo : (2:ℕ).Coprime (p*q))
    (hr : r.Prime) (hr2 : ¬2∣r)
    (hpR : p.Coprime r) (hqR : q.Coprime r)
    (hpT : p.Coprime T) (hqT : q.Coprime T) (hT : 0<T) (hrT : r.Coprime T)
    (hFunding : r∣G q L) (hTsig : sig T*2=p*T) :
    ∃ t : ℕ, q^t ∣ r+1 ∧ ¬q^(t+1) ∣ r+1 ∧ ∀ a b : ℕ, L∣b+t+1 →
      ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  have heven : 2∣r+1 := by
    apply Nat.dvd_of_mod_eq_zero
    have hro : r%2=1 := by
      have hrno : r%2≠0 := fun h => hr2 (Nat.dvd_of_mod_eq_zero h)
      omega
    rw [Nat.add_mod,hro]
  obtain ⟨V,hV⟩ := heven
  have hv0 : V≠0 := by
    intro h
    simp [h] at hV
  obtain ⟨t,U,hU,hUq⟩ := extract hq hv0
  have hV' : r+1=(2*q^t)*U := by rw [hV,hU]; ring
  have hd : q^t∣r+1 := by
    refine ⟨2*U,?_⟩
    rw [hV']; ring
  have hn : ¬q^(t+1)∣r+1 := by
    intro h
    obtain ⟨W,hW⟩ := h
    have hqc : ¬q∣2 := hq.coprime_iff_not_dvd.mp
      ((Nat.coprime_mul_iff_right.mp hTwo).2.symm)
    apply hUq
    have hh : 2*U=q*W := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos t)
      calc
        q^t*(2*U) = r+1 := by rw [hV']; ring
        _ = q^t*(q*W) := by rw [hW,pow_succ]; ring
    exact (hq.dvd_mul.mp (hh ▸ dvd_mul_right q W)).resolve_left hqc
  refine ⟨t,hd,hn,?_⟩
  apply moving_toggle_strip hp hq hpq hTwo hpR hqR hpT hqT hr.pos hT hrT hFunding hTsig
  · rw [sigprime hr,hV']
    exact dvd_mul_right _ _
  · simpa only [sigprime hr] using hn

#print axioms moving_toggle_strip
#print axioms prime_donor_strip

theorem quintic_donor_at_most_three {q r : ℕ} (hq : q.Prime) (hq5 : 5≤q)
    (_hr : r.Prime) (hrOdd : ¬2∣r) (hrF : r∣G q 5) : ¬q^4∣r+1 := by
  intro hh
  obtain ⟨z,hz⟩ := hh
  have hqo : q%2=1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have hro : r%2=1 := by
    have h : r%2≠0 := fun h' => hrOdd (Nat.dvd_of_mod_eq_zero h')
    omega
  have hze : z%2=0 := by
    have he := congrArg (fun n : ℕ => n%2) hz
    simp only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod,hqo,hro] at he
    simpa using he.symm
  have hz2 : 2≤z := by
    by_cases h : z=0
    · simp [h] at hz
    · omega
  have hl : 2*q^4 ≤ r+1 := by
    rw [hz,mul_comm 2]
    exact Nat.mul_le_mul_left _ hz2
  have hf := Gpos q 5 (by decide)
  have hrle := Nat.le_of_dvd hf hrF
  have hqone : 1≤q := by omega
  have hq2 : q ≤ q^2 := by simpa [pow_two] using Nat.mul_le_mul_left q hqone
  have hq3 : q^2 ≤ q^3 := Nat.pow_le_pow_right hqone (by decide)
  have hq4 : 5*q^3 ≤ q^4 := by
    calc
      5*q^3 ≤ q*q^3 := Nat.mul_le_mul_right _ hq5
      _ = _ := by ring
  rw [G5] at hrle
  omega

theorem quintic_mixed_strips {p q r s T : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq5 : 5≤q) (hpq : p.Coprime q)
    (hTwo : (2:ℕ).Coprime (p*q))
    (hR : r.Prime) (hS : s.Prime) (rOdd : ¬2∣r) (sOdd : ¬2∣s)
    (hpR : p.Coprime r) (hqR : q.Coprime r) (hpS : p.Coprime s) (hqS : q.Coprime s)
    (hpT : p.Coprime T) (hqT : q.Coprime T) (hT : 0<T)
    (hrT : r.Coprime T) (hsT : s.Coprime T)
    (hrF : r∣G q 5) (hsF : s∣G q 5) (hTsig : sig T*2=p*T)
    (rneutral : ¬q∣r+1) (sactive : q∣s+1) :
    ∃ t : ℕ, 1≤t ∧ t≤3 ∧ ∀ a b : ℕ, (5∣b+1) ∨ (5∣b+t+1) →
      ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  obtain ⟨t,ht,ht',hphase⟩ :=
    prime_donor_strip hp hq hpq hTwo hS sOdd hpS hqS hpT hqT hT hsT hsF hTsig
  have htLo : 1≤t := by
    by_contra! hh
    have h0 : t=0 := by omega
    exact ht' (by simpa [h0] using sactive)
  have htHi : t≤3 := by
    by_contra! hh
    exact quintic_donor_at_most_three hq hq5 hS sOdd hsF
      ((pow_dvd_pow _ (show 4≤t by omega)).trans ht)
  refine ⟨t,htLo,htHi,fun a b hb => ?_⟩
  rcases hb with e|e
  · exact neutral_prime_cover hp hq hpq hTwo hR rOdd
      (hp.coprime_iff_not_dvd.mp hpR) (hq.coprime_iff_not_dvd.mp hqR) rneutral
      hpT hqT hT hrT (by obtain ⟨k,hk⟩ := e; rw [hk]; exact period_funding hrF) hTsig
  · exact hphase a b e

#print axioms quintic_mixed_strips

theorem two_factor_quintic_strips {p q r s T v U V : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (hTwo : (2:ℕ).Coprime (p*q))
    (hR : r.Prime) (hS : s.Prime) (hrs : r.Coprime s)
    (hpR : p.Coprime r) (hqR : q.Coprime r) (hpS : p.Coprime s) (hqS : q.Coprime s)
    (hpT : p.Coprime T) (hqT : q.Coprime T) (hT : 0<T)
    (hrT : r.Coprime T) (hsT : s.Coprime T)
    (hF : G q 5=r*s) (hTsig : sig T*2=p*T)
    (_hV : 1≤v) (_hV' : v≤2)
    (hrσ : r+1=2*q*U) (hsσ : s+1=2*q^v*V)
    (hu : ¬q∣U) (hv : ¬q∣V) :
    ∀ a b : ℕ, (5∣b+2) ∨ (5∣b+v+2) →
      ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  have hq2 : ¬q∣2 := hq.coprime_iff_not_dvd.mp ((Nat.coprime_mul_iff_right.mp hTwo).2.symm)
  have exact_v {N t W : ℕ} (he : N=2*q^t*W) (hw : ¬q∣W) :
      (2*q^t∣N) ∧ (¬q^(t+1)∣N) := by
    refine ⟨⟨W,he⟩,?_⟩
    intro h
    obtain ⟨A,hA⟩ := h
    have hh : 2*W=q*A := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos t)
      calc
        q^t*(2*W) = N := by rw [he]; ring
        _ = q^t*(q*A) := by rw [hA,pow_succ]; ring
    exact hw ((hq.dvd_mul.mp (hh ▸ dvd_mul_right q A)).resolve_left hq2)
  have hrEq : sig r=2*q^1*U := by simpa [sigprime hR] using hrσ
  have hUV : ¬q∣2*U*V := by
    intro hh
    rcases hq.dvd_mul.mp hh with h|h
    · exact (hq.dvd_mul.mp h).elim hq2 hu
    · exact hv h
  have hrsEq : sig (r*s)=2*q^(1+v)*(2*U*V) := by
    rw [sigmul hrs,sigprime hR,sigprime hS,hrσ,hsσ,pow_add]
    ring
  have hOne := exact_v hrEq hu
  have hBoth := exact_v hrsEq hUV
  intro a b h
  rcases h with h|h
  · have hFunding : r∣G q 5 := by rw [hF]; exact dvd_mul_right _ _
    apply moving_toggle_strip hp hq hpq hTwo hpR hqR hpT hqT hR.pos hT hrT hFunding hTsig
      hOne.1 hOne.2 a b
    convert h using 1
  · have hFunding : r*s∣G q 5 := by rw [hF]
    apply moving_toggle_strip hp hq hpq hTwo (hpR.mul_right hpS) (hqR.mul_right hqS)
      hpT hqT (Nat.mul_pos hR.pos hS.pos) hT (hrT.mul_left hsT)
      hFunding hTsig hBoth.1 hBoth.2 a b
    have he : b+(1+v)+1=b+v+2 := by omega
    rwa [he]

#print axioms two_factor_quintic_strips

theorem quintic_not_square {q : ℕ} (hq : q.Prime) (hq5 : 5≤q) :
    ∀ x : ℕ, x^2 ≠ G q 5 := by
  have hqo : q%2=1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  let k := q/2
  have hkq : q=2*k+1 := by dsimp [k]; omega
  have hk2 : 2≤k := by omega
  have hxL : G q 5 = (q^2+k)^2+(7*k^2+10*k+4) := by
    rw [G5,hkq]
    ring
  have hxU : (q^2+k+1)^2+1=G q 5+k^2 := by
    rw [G5,hkq]
    ring
  have hkk : 4≤k^2 := by
    simpa using Nat.pow_le_pow_left hk2 2
  intro x hx
  by_cases h : x≤q^2+k
  · have hh := Nat.pow_le_pow_left h 2
    omega
  · have hh := Nat.pow_le_pow_left (show q^2+k+1≤x by omega) 2
    omega

/-- Both active, distinct factors provide delays 1 and 1+v (v=1 or 2). -/
theorem quintic_active_pair_charges {q r s : ℕ} (hq : q.Prime) (hq5 : 5≤q)
    (_hr : r.Prime) (_hs : s.Prime) (hrs : r≤s) (hF : G q 5=r*s)
    (rOdd : ¬2∣r) (sOdd : ¬2∣s) (ra : q∣r+1) (sa : q∣s+1) :
    ∃ v U V : ℕ, 1≤v ∧ v≤2 ∧ r+1=2*q*U ∧ s+1=2*q^v*V ∧ ¬q∣U ∧ ¬q∣V := by
  have rO : r%2=1 := by
    have h : r%2≠0 := fun e => rOdd (Nat.dvd_of_mod_eq_zero e)
    omega
  have sO : s%2=1 := by
    have h : s%2≠0 := fun e => sOdd (Nat.dvd_of_mod_eq_zero e)
    omega
  have hqo : q%2=1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have rLow : 2*q≤r+1 := by
    obtain ⟨z,hz⟩ := ra
    have hze : z%2=0 := by
      have he := congrArg (fun n : ℕ => n%2) hz
      simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,rO,hqo] at he
      simpa using he.symm
    have hz2 : 2≤z := by
      by_cases h : z=0
      · simp [h] at hz
      · omega
    rw [hz,mul_comm 2]
    exact Nat.mul_le_mul_left _ hz2
  have rsq : r^2≤G q 5 := by
    rw [hF,pow_two]
    exact Nat.mul_le_mul_left _ hrs
  have rNot2 := quintic_size_bound hq hq5 rO rsq
  have sNot3 : ¬q^3∣s+1 := by
    intro h
    have hsLo : q^3≤s+1 := Nat.le_of_dvd (by omega) h
    have hq0 := hq.pos
    have hq3 : 0<q^3 := pow_pos hq0 _
    have hr' : q+2≤r := by omega
    have hmul : (q+2)*(q^3-1) ≤ r*s :=
      Nat.mul_le_mul hr' (by omega)
    have h1 : (q+2)*(q^3-1) = (q+2)*q^3-(q+2) := by rw [Nat.mul_sub_left_distrib,mul_one]
    rw [h1,←hF,G5] at hmul
    have hn : (q+2)*q^3 ≤ q^4+q^3+q^2+q+1+(q+2) := by omega
    have hContr : q^2+2*q+3<q^3 := by
      have hqq : q≤q^2 := by simpa [pow_two] using Nat.mul_le_mul_left q (show 1≤q by omega)
      have h4 : 5*q^2≤q^3 := by
        calc
          _ ≤ q*q^2 := Nat.mul_le_mul_right _ hq5
          _ = _ := by ring
      omega
    have he : (q+2)*q^3=q^4+2*q^3 := by ring
    omega
  have extract_even (n : ℕ) (hn : 2∣n) (hn0 : n≠0) :
      ∃ t W : ℕ, n=2*q^t*W ∧ ¬q∣W := by
    obtain ⟨J,hJ⟩ := hn
    have hJ0 : J≠0 := by intro h; simp [h] at hJ; exact hn0 hJ
    obtain ⟨t,W,hW,hWq⟩ := extract hq hJ0
    exact ⟨t,W,by rw [hJ,hW]; ring,hWq⟩
  have re : 2∣r+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,rO]
  have se : 2∣s+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,sO]
  obtain ⟨u,U,hU,hUn⟩ := extract_even (r+1) re (by omega)
  obtain ⟨v,V,hV,hVn⟩ := extract_even (s+1) se (by omega)
  have hqno : ¬q∣2 := by
    intro h
    have hh := Nat.le_of_dvd (by decide : 0<2) h
    omega
  have hn0 {n t W : ℕ} (h : n=2*q^t*W) (hn : ¬q∣W) (ha : q∣n) : 1≤t := by
    by_contra! hh
    have h0 : t=0 := by omega
    rw [h,h0,pow_zero,mul_one] at ha
    exact (hq.dvd_mul.mp ha).elim hqno hn
  have hnb {n t W l : ℕ} (h : n=2*q^t*W) (hn : ¬q^l∣n) : t<l := by
    by_contra! hh
    apply hn
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ hh) _) _
  have hu1 : u=1 := by
    have hh := hn0 hU hUn ra
    have hh' := hnb hU rNot2
    omega
  refine ⟨v,U,V,hn0 hV hVn sa,by have := hnb hV sNot3; omega,?_,hV,hUn,hVn⟩
  simpa [hu1] using hU

#print axioms quintic_not_square
#print axioms quintic_active_pair_charges

theorem qmul_minus_one (q : ℕ) (hq : 2≤q) : ((q-1)*(q-1))%q=1 := by
  let k := q-2
  have he : q=k+2 := by dsimp [k]; omega
  have h1 : q-1=k+1 := by omega
  have ha : (q-1)*(q-1)=q*k+1 := by rw [h1,he]; ring
  rw [ha,Nat.add_mod,Nat.mul_mod]
  have hh : 1<q := by omega
  simp [Nat.mod_eq_of_lt hh]

theorem mod_minus_one_of_dvd_succ {q r : ℕ} (hq : 2≤q) (h : q∣r+1) :
    r%q=q-1 := by
  have hq0 : 0<q := by omega
  have hq1 : 1<q := by omega
  have he := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod,Nat.mod_eq_of_lt hq1] at he
  have hh := Nat.mod_lt r hq0
  by_contra! hne
  have hlt : r%q+1<q := by omega
  rw [Nat.mod_eq_of_lt hlt] at he
  omega

theorem prod_mod_minus_one {q : ℕ} (hq : 2≤q) (l : List ℕ)
    (h : ∀ r ∈ l, q∣r+1) : l.prod%q = if l.length%2=0 then 1 else q-1 := by
  have hq1 : 1<q := by omega
  have hq0 : 0<q := by omega
  induction l with
  | nil => simp [Nat.mod_eq_of_lt hq1]
  | cons r rs ih =>
    have hr := mod_minus_one_of_dvd_succ hq (h r (by simp))
    have ht := ih (fun r e => h r (by simp [e]))
    rw [List.prod_cons,Nat.mul_mod,hr,ht,List.length_cons]
    by_cases h0 : rs.length%2=0
    · have h1 : (rs.length+1)%2≠0 := by omega
      simp only [h0,h1,if_true,if_false,mul_one]
      exact Nat.mod_eq_of_lt (by omega)
    · have h1 : (rs.length+1)%2=0 := by omega
      simp only [h0,h1,if_true,if_false]
      exact qmul_minus_one q hq

theorem list_prod_lower (L : ℕ) (l : List ℕ) (h : ∀ r ∈ l, L≤r) :
    L^l.length≤l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,List.prod_cons,pow_succ,mul_comm (L^xs.length)]
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun x e => h x (by simp [e])))

theorem quintic_all_active_factorization {q : ℕ} (hq : q.Prime) (hq5 : 5≤q)
    (ha : ∀ r : ℕ, r.Prime → r∣G q 5 → q∣r+1) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r<s ∧ G q 5=r*s := by
  let F := G q 5
  let l := F.primeFactorsList
  have hq0 := hq.pos
  have hf : 0<F := Gpos _ _ (by decide)
  have hprod : l.prod=F := Nat.prod_primeFactorsList (Nat.ne_of_gt hf)
  have hqOdd : q%2=1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have h2F : ¬2∣F := by
    intro h
    have hm := Nat.mod_eq_zero_of_dvd h
    dsimp [F] at hm
    rw [G5] at hm
    have h' : (q^4+q^3+q^2+q+1)%2 = ((q%2)^4+(q%2)^3+(q%2)^2+q%2+1)%2 := by
      simp only [Nat.add_mod,Nat.pow_mod,Nat.mod_mod]
    rw [h',hqOdd] at hm
    norm_num at hm
  have hAct (r : ℕ) (hr : r∈l) : q∣r+1 :=
    ha r (Nat.prime_of_mem_primeFactorsList hr) (Nat.dvd_of_mem_primeFactorsList hr)
  have hLow (r : ℕ) (hr : r∈l) : 2*q-1≤r := by
    have hnd : ¬2∣r := fun h => h2F (h.trans (Nat.dvd_of_mem_primeFactorsList hr))
    have hrOdd : r%2=1 := by
      have hn0 : r%2≠0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
      omega
    obtain ⟨z,hz⟩ := hAct r hr
    have hze : z%2=0 := by
      have hm := congrArg (fun n : ℕ => n%2) hz
      simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,hrOdd,hqOdd] at hm
      simpa using hm.symm
    have hz2 : 2≤z := by
      by_cases h : z=0
      · simp [h] at hz
      · omega
    have hb : 2*q≤r+1 := by
      rw [hz,mul_comm 2]
      exact Nat.mul_le_mul_left _ hz2
    omega
  have hEven : l.length%2=0 := by
    have hh := prod_mod_minus_one (q:=q) (by omega) l hAct
    have hmod : F%q=1 := own_mod q 4 hq.one_lt
    rw [hprod,hmod] at hh
    by_contra! h
    simp only [h,if_false] at hh
    omega
  have hShort : l.length<4 := by
    by_contra! h
    have h1 : 1≤2*q-1 := by omega
    have h2 := Nat.pow_le_pow_right h1 h
    have hb := h2.trans (list_prod_lower _ l hLow)
    rw [hprod] at hb
    have hq1 : 1≤q := by omega
    have hq2 : q≤q^2 := by simpa [pow_two] using Nat.mul_le_mul_left q hq1
    have hq3 : q^2≤q^3 := Nat.pow_le_pow_right hq1 (by decide)
    have hq4 : 4*q^3≤q^4 := by
      calc
        4*q^3 ≤ q*q^3 := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have hFb : F≤2*q^4 := by
      change G q 5≤2*q^4
      rw [G5]
      omega
    have h3 : 3*q ≤ 2*(2*q-1) := by omega
    have hh := Nat.pow_le_pow_left h3 4
    have hs : 81*q^4≤16*(2*q-1)^4 := by nlinarith only [hh]
    have hq4pos : 0<q^4 := by positivity
    omega
  have hNonempty : l.length≠0 := by
    intro hh
    have hl : l=[] := List.length_eq_zero_iff.mp hh
    rw [hl,List.prod_nil] at hprod
    change 1=G q 5 at hprod
    rw [G5] at hprod
    omega
  have hlen : l.length=2 := by omega
  have hList (xs : List ℕ) (hsize : xs.length=2) : ∃ r s : ℕ, xs=[r,s] := by
    cases xs with
    | nil => simp at hsize
    | cons r rs =>
      cases rs with
      | nil => simp at hsize
      | cons s ss =>
        have hzero : ss.length=0 := by simpa using hsize
        exact ⟨r,s,by simp [List.length_eq_zero_iff.mp hzero]⟩
  obtain ⟨r,s,hl⟩ := hList l hlen
  have hr := Nat.prime_of_mem_primeFactorsList (show r∈l by simp [hl])
  have hs := Nat.prime_of_mem_primeFactorsList (show s∈l by simp [hl])
  have hF : G q 5=r*s := by simpa [hl,F] using hprod.symm
  have hne : r≠s := by
    intro h
    apply quintic_not_square hq hq5 r
    rw [hF,←h,pow_two]
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨r,s,hr,hs,h,hF⟩
  · exact ⟨s,r,hs,hr,h,by rw [hF,mul_comm]⟩

#print axioms quintic_all_active_factorization

theorem quintic_all_active_strips {p q T : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq5 : 5≤q) (hpq : p.Coprime q)
    (hTwo : (2:ℕ).Coprime (p*q))
    (hpT : p.Coprime T) (hqT : q.Coprime T) (hT : 0<T) (hTsig : sig T*2=p*T)
    (ha : ∀ r : ℕ, r.Prime → r∣G q 5 → q∣r+1)
    (hc : ∀ r : ℕ, r.Prime → r∣G q 5 → ¬2∣r ∧ p.Coprime r ∧ r.Coprime T) :
    ∃ v : ℕ, 1≤v ∧ v≤2 ∧ ∀ a b : ℕ, (5∣b+2) ∨ (5∣b+v+2) →
      ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  obtain ⟨r,s,hr,hs,hrs,hF⟩ := quintic_all_active_factorization hq hq5 ha
  have hrF : r∣G q 5 := by rw [hF]; exact dvd_mul_right _ _
  have hsF : s∣G q 5 := by rw [hF]; exact dvd_mul_left _ _
  have hqF : ¬q∣G q 5 := own_not_dvd hq.one_lt (by decide)
  have hqR := hq.coprime_iff_not_dvd.mpr (fun h => hqF (h.trans hrF))
  have hqS := hq.coprime_iff_not_dvd.mpr (fun h => hqF (h.trans hsF))
  obtain ⟨hr2,hpR,hrT⟩ := hc r hr hrF
  obtain ⟨hs2,hpS,hsT⟩ := hc s hs hsF
  obtain ⟨v,U,V,hvl,hvh,hrσ,hsσ,hu,hv⟩ :=
    quintic_active_pair_charges hq hq5 hr hs (Nat.le_of_lt hrs) hF hr2 hs2
      (ha r hr hrF) (ha s hs hsF)
  exact ⟨v,hvl,hvh,two_factor_quintic_strips hp hq hpq hTwo hr hs
    ((Nat.coprime_primes hr hs).mpr (Nat.ne_of_lt hrs)) hpR hqR hpS hqS
    hpT hqT hT hrT hsT hF hTsig hvl hvh hrσ hsσ hu hv⟩

#print axioms quintic_all_active_strips

theorem quintic_two_active_residue_families {p q T : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq5 : 5≤q) (hpq : p.Coprime q)
    (hTwo : (2:ℕ).Coprime (p*q))
    (hpT : p.Coprime T) (hqT : q.Coprime T) (hT : 0<T) (hTsig : sig T*2=p*T)
    (hc : ∀ r : ℕ, r.Prime → r∣G q 5 → ¬2∣r ∧ p.Coprime r ∧ r.Coprime T)
    (hAny : ∃ r : ℕ, r.Prime ∧ r∣G q 5 ∧ q∣r+1) :
    ∃ t₁ t₂ : ℕ, t₁<t₂ ∧ t₂≤3 ∧ ∀ a b : ℕ, (5∣b+t₁+1) ∨ (5∣b+t₂+1) →
      ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  by_cases ha : ∀ r : ℕ, r.Prime → r∣G q 5 → q∣r+1
  · obtain ⟨v,hvl,hvh,h⟩ := quintic_all_active_strips hp hq hq5 hpq hTwo hpT hqT hT hTsig ha hc
    refine ⟨1,v+1,by omega,by omega,fun a b hb => h a b ?_⟩
    convert hb using 1
    omega
  · push Not at ha
    obtain ⟨r,hr,hrF,hrn⟩ := ha
    obtain ⟨s,hs,hsF,hsa⟩ := hAny
    obtain ⟨hr2,hpR,hrT⟩ := hc r hr hrF
    obtain ⟨hs2,hpS,hsT⟩ := hc s hs hsF
    have hqF : ¬q∣G q 5 := own_not_dvd hq.one_lt (by decide)
    have hqR := hq.coprime_iff_not_dvd.mpr (fun h => hqF (h.trans hrF))
    have hqS := hq.coprime_iff_not_dvd.mpr (fun h => hqF (h.trans hsF))
    obtain ⟨t,htl,hth,h⟩ := quintic_mixed_strips hp hq hq5 hpq hTwo hr hs hr2 hs2
      hpR hqR hpS hqS hpT hqT hT hrT hsT hrF hsF hTsig hrn hsa
    exact ⟨0,t,by omega,hth,fun a b hb => h a b (by simpa using hb)⟩

#print axioms quintic_two_active_residue_families
end Phase19
