import CrossCarry
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

set_option linter.style.haveILetI false

namespace ChargeArithmetic
open Phase19 CrossCarry

theorem G_times {x m n : ℕ} : G x (m*n)=G x m*G (x^m) n := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    rw [Nat.mul_succ,Gadd,ih,Gsucc,pow_mul]
    ring

theorem G_sub_one (x n : ℕ) (hx : 1≤x) : (x-1)*G x n=x^n-1 := by
  have h : (x-1)+1=x := by omega
  have hh := geom_sum_mul_add (x-1) n
  rw [h] at hh
  change G x n*(x-1)+1=x^n at hh
  rw [mul_comm (x-1),←hh,Nat.add_sub_cancel]

theorem G_mod_one {x r : ℕ} (hr : 1<r) (hx : x%r=1) (n : ℕ) :
    G x n % r = n % r := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    rw [Gsucc,Nat.add_mod,ih,Nat.pow_mod,hx,one_pow,Nat.mod_eq_of_lt hr]
    rw [Nat.add_mod n 1,Nat.mod_eq_of_lt hr]

theorem G_prime_power_dvd {x r k : ℕ} (hr : 1<r) (hx : x%r=1) :
    r^k∣G x (r^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm : x^(r^k)%r=1 := by rw [Nat.pow_mod,hx,one_pow,Nat.mod_eq_of_lt hr]
    have hn : r∣G (x^(r^k)) r := by
      apply Nat.dvd_of_mod_eq_zero
      rw [G_mod_one hr hm,Nat.mod_self]
    rw [pow_succ,G_times]
    exact Nat.mul_dvd_mul ih hn

theorem geom_prime_power_funding {q r E L : ℕ} (hr : 1<r) (hSq : q^2%r=1)
    (hd : 2*r^E∣L) : r^E∣G q L := by
  have h : r^E∣G q (2*r^E) := by
    rw [G_times]
    exact dvd_mul_of_dvd_right (G_prime_power_dvd hr hSq) _
  obtain ⟨k,hk⟩ := hd
  rw [hk]
  exact period_funding h

theorem val_eq_padic {p n : ℕ} (hp : p.Prime) (hn : n≠0) :
    n.factorization p=padicValNat p n := by
  letI : Fact p.Prime := ⟨hp⟩
  apply Nat.le_antisymm
  · exact (padicValNat_dvd_iff_le hn).mp
      ((hp.pow_dvd_iff_le_factorization hn).mpr (le_refl _))
  · exact (hp.pow_dvd_iff_le_factorization hn).mp
      ((padicValNat_dvd_iff_le hn).mpr (le_refl _))

theorem lte_pow_sub_one {p x n : ℕ} (hp : p.Prime) (hpo : Odd p) (hx : 1<x)
    (hpD : p∣x-1) (hpX : ¬p∣x) (hn : n≠0) :
    (x^n-1).factorization p=(x-1).factorization p+n.factorization p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hxN : x-1≠0 := by omega
  have hxP : 1<x^n := by simpa using (Nat.pow_lt_pow_left hx hn)
  have hxPN : x^n-1≠0 := by omega
  rw [val_eq_padic hp hxPN,val_eq_padic hp hxN,val_eq_padic hp hn]
  simpa using padicValNat.pow_sub_pow hpo hx hpD hpX hn

theorem natural_fermat {p x : ℕ} (hp : p.Prime) (hx : 0<x) (hd : ¬p∣x) :
    p∣x^(p-1)-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hC : (x:ZMod p)≠0 := fun h => hd ((ZMod.natCast_eq_zero_iff x p).mp h)
  have hF := ZMod.pow_card_sub_one_eq_one hC
  have hpN : 1≤x^(p-1) := Nat.succ_le_of_lt (pow_pos hx _)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub hpN,Nat.cast_pow,Nat.cast_one,hF,sub_self]

theorem mod_one_iff_dvd_sub_one {p x : ℕ} (hp : 1<p) (hx : 0<x) :
    x%p=1 ↔ p∣x-1 := by
  have he : x-1+1=x := by omega
  constructor
  · intro hm
    apply Nat.dvd_of_mod_eq_zero
    by_contra! h
    have hmlt := Nat.mod_lt (x-1) (show 0<p by omega)
    have hmx : x%p=((x-1)%p+1)%p := by
      calc
        _ = ((x-1)+1)%p := congrArg (fun n : ℕ => n%p) he.symm
        _ = _ := by rw [Nat.add_mod,Nat.mod_eq_of_lt hp]
    by_cases hlt : (x-1)%p+1<p
    · rw [Nat.mod_eq_of_lt hlt,hm] at hmx
      omega
    · have hEq : (x-1)%p+1=p := by omega
      rw [hEq,Nat.mod_self,hm] at hmx
      omega
  · intro h
    rw [←he,Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.mod_eq_of_lt hp,zero_add,
      Nat.mod_eq_of_lt hp]

theorem power_q_coprime_order {p q x k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p<q) (hx : 0<x) (hx1 : ¬p∣x-1) :
    ¬p∣x^(q^k)-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro h
  have hxD : 1≤x^(q^k) := Nat.succ_le_of_lt (pow_pos hx _)
  have h0 : (↑(x^(q^k)-1):ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_sub hxD,Nat.cast_pow,Nat.cast_one,sub_eq_zero] at h0
  have hc : (x:ZMod p)≠0 := by
    intro hh
    rw [hh,zero_pow (pow_ne_zero _ (Nat.ne_of_gt hq.pos))] at h0
    exact zero_ne_one h0
  have hOrdQ := orderOf_dvd_of_pow_eq_one h0
  have hOrdP := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hc)
  obtain ⟨v,hvk,hv⟩ := (Nat.dvd_prime_pow hq).mp hOrdQ
  have hv0 : v=0 := by
    by_contra! hh
    have hDq : q∣orderOf (x:ZMod p) := by
      rw [hv]; exact dvd_pow_self _ hh
    have hqP := Nat.le_of_dvd (show 0<p-1 by have := hp.one_lt; omega) (hDq.trans hOrdP)
    omega
  have hOrd1 : orderOf (x:ZMod p)=1 := by simp [hv,hv0]
  have hxC := pow_orderOf_eq_one (x:ZMod p)
  rw [hOrd1,pow_one] at hxC
  have hxZ : (↑(x-1):ZMod p)=0 := by rw [Nat.cast_sub (show 1≤x by omega),Nat.cast_one,hxC,sub_self]
  exact hx1 ((ZMod.natCast_eq_zero_iff _ _).mp hxZ)

#print axioms geom_prime_power_funding
#print axioms lte_pow_sub_one
#print axioms power_q_coprime_order

theorem factorization_coprime_zero {p n : ℕ} (hp : p.Prime) (hc : p.Coprime n) :
    n.factorization p=0 :=
  Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hc)

theorem two_prime_split {p q N : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (hN : N≠0) :
    ∃ U : ℕ, N=p^(N.factorization p)*q^(N.factorization q)*U ∧ U.Coprime (p*q) := by
  let t := N.factorization q
  obtain ⟨K,hK,hKq⟩ := exact_factor hq hN
  have hK' : N=q^t*K := hK
  have hK0 : K≠0 := by intro h; simp [h] at hK; exact hN hK
  have hKv : N.factorization p=K.factorization p := by
    rw [hK',Nat.factorization_mul (pow_ne_zero _ (Nat.ne_of_gt hq.pos)) hK0,
      Finsupp.add_apply,factorization_coprime_zero hp (hpq.pow_right _),zero_add]
  obtain ⟨U,hU,hUp⟩ := exact_factor hp hK0
  have hUq : ¬q∣U := fun h => hKq (hU ▸ dvd_mul_of_dvd_right h _)
  refine ⟨U,?_,(hp.coprime_iff_not_dvd.mpr hUp).symm.mul_right
      (hq.coprime_iff_not_dvd.mpr hUq).symm⟩
  calc
    N = q^t*K := hK'
    _ = q^t*(p^(K.factorization p)*U) := congrArg (fun z : ℕ => q^t*z) hU
    _ = _ := by rw [hKv]; change q^t*(p^(K.factorization p)*U)=p^(K.factorization p)*q^t*U; ring

theorem raw_lifted_charge {q r d t : ℕ} (hq : q.Prime) (hqo : Odd q)
    (hr1 : 1<r) (hrq : r<q) (hd : 0<d) (ht : 0<t)
    (hUnit : (r^d-1).factorization q=1) :
    (G r (d*q^(t-1))).factorization q=t := by
  have hr0 : 0<r := by omega
  have hreq : ¬q∣r := fun h => (not_le_of_gt hrq) (Nat.le_of_dvd hr0 h)
  have hX : 1<r^d := by simpa using (Nat.pow_lt_pow_left hr1 (Nat.ne_of_gt hd))
  have hXq : ¬q∣r^d := fun h => hreq (hq.dvd_of_dvd_pow h)
  have hv : q∣r^d-1 := by
    have hdv := (hq.pow_dvd_iff_le_factorization (k:=1) (show r^d-1≠0 by omega)).mpr
      (by rw [hUnit])
    simpa using hdv
  have hn : q^(t-1)≠0 := pow_ne_zero _ (Nat.ne_of_gt hq.pos)
  have hh := lte_pow_sub_one hq hqo hX hv hXq hn
  rw [←pow_mul,hUnit,Nat.factorization_pow,Finsupp.smul_apply,hq.factorization_self] at hh
  change (r^(d*q^(t-1))-1).factorization q = 1+(t-1)*1 at hh
  rw [←G_sub_one _ _ (by omega)] at hh
  have hg0 : G r (d*q^(t-1))≠0 := Nat.ne_of_gt (Gpos _ _ (Nat.mul_pos hd (Nat.pos_of_ne_zero hn)))
  have hQsmall : ¬q∣r-1 := fun h => by have hh := Nat.le_of_dvd (show 0<r-1 by omega) h; omega
  rw [Nat.factorization_mul (show r-1≠0 by omega) hg0,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hQsmall,zero_add] at hh
  omega

theorem fixed_p_charge {p q r d t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p.Coprime q) (_hr : 0<r) (hd : 0<d) (hx : r^d%p=1) :
    (G r (d*q^(t-1))).factorization p=(G r d).factorization p := by
  have hN0 : 0<q^(t-1) := pow_pos hq.pos _
  have hNq : ¬p∣q^(t-1) := fun h => (hp.coprime_iff_not_dvd.mp hpq) (hp.dvd_of_dvd_pow h)
  have hB : ¬p∣G (r^d) (q^(t-1)) := by
    intro h
    have h0 := Nat.mod_eq_zero_of_dvd h
    rw [G_mod_one hp.one_lt hx] at h0
    exact hNq (Nat.dvd_of_mod_eq_zero h0)
  rw [G_times,Nat.factorization_mul (Nat.ne_of_gt (Gpos r d hd))
    (Nat.ne_of_gt (Gpos _ _ hN0)),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hB,add_zero]

theorem shifted_charge_buffer_certificate {p q a b k j : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (hMenu : ∀ t : ℕ, 0<t → t≤k → ∃ H D U : ℕ, 0<H ∧ p.Coprime H ∧ q.Coprime H ∧
      p.Coprime D ∧ D∣G q (b+k+1) ∧ U.Coprime (p*q) ∧ sig H*D=p^j*q^t*U*H)
    (hBound : ¬q^k∣G p (a+(G q (b+k+1)).factorization p+j+1)) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  let v := (G q (b+k+1)).factorization p
  let c := (G p (a+v+j+1)).factorization q
  let t := k-c
  have hp0 : G p (a+v+j+1)≠0 := Nat.ne_of_gt (Gpos _ _ (by omega))
  have hc : c<k := by
    by_contra! hc
    exact hBound ((hq.pow_dvd_iff_le_factorization hp0).mpr hc)
  have ht : 0<t := by dsimp [t]; omega
  have hct : c+t=k := by dsimp [t]; omega
  obtain ⟨H,D,U,hH,hpH,hqH,hpD,hFD,hU,hS⟩ := hMenu t ht (by dsimp [t]; omega)
  obtain ⟨J,hF,hJ⟩ := extract_funded_at_value hp hq (show 0<b+k+1 by omega) hpD hFD
  obtain ⟨K,hP,hKq⟩ := exact_factor hq hp0
  have hPK : G p (a+v+j+1)=q^c*K := hP
  have hK := g_quotient_coprime hp hq (show 0<a+v+j+1 by omega) hPK hKq
  have hb : b+c+t+1=b+k+1 := by omega
  exact split_funded_certificate (c:=c) (t:=t) (v:=v) (j:=j) (Dp:=1) hp hq hpq
    hpH hqH hH hU hJ hK (by simpa using hP) (by rw [hb]; exact hF) (by simpa using hS)

/-- A positive menu using a single helper prime, no p-neutrality hypothesis.
For each capacity k the uncovered a form at most one order class. -/
theorem prime_power_buffer {p q r d a b k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqo : Odd q) (hpq : p.Coprime q)
    (hr : r.Prime) (hrq : r<q) (hpr : p.Coprime r) (hd : 0<d)
    (hUnit : (r^d-1).factorization q=1) (hFp : r^d%p=1)
    (hSq : q^2%r=1)
    (hFund : 2*r^(d*q^(k-1)-1)∣b+k+1)
    (hBound : ¬q^k∣G p (a+(G q (b+k+1)).factorization p+(G r d).factorization p+1)) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  apply shifted_charge_buffer_certificate hp hq hpq (j:=(G r d).factorization p) _ hBound
  intro t ht htk
  let n := d*q^(t-1)
  let H := r^(n-1)
  have hn : 0<n := Nat.mul_pos hd (pow_pos hq.pos _)
  have hn1 : n-1+1=n := by omega
  have hσ : sig H=G r n := by dsimp [H]; rw [gpow hr,hn1]
  have h0 : G r n≠0 := Nat.ne_of_gt (Gpos _ _ hn)
  have hqR : q.Coprime r := (Nat.coprime_primes hq hr).mpr (Nat.ne_of_gt hrq)
  have hE : n-1≤d*q^(k-1)-1 := by
    have hh : q^(t-1)≤q^(k-1) := Nat.pow_le_pow_right (by have := hq.pos; omega) (by omega)
    have hf := Nat.mul_le_mul_left d hh
    dsimp [n]; omega
  have hFwhole : r^(d*q^(k-1)-1)∣G q (b+k+1) :=
    geom_prime_power_funding hr.one_lt hSq hFund
  have hFD : H∣G q (b+k+1) := (pow_dvd_pow r hE).trans hFwhole
  obtain ⟨U,hU,hUc⟩ := two_prime_split hp hq hpq h0
  have hP : (G r n).factorization p=(G r d).factorization p :=
    fixed_p_charge hp hq hpq hr.pos hd hFp (t:=t)
  have hQ : (G r n).factorization q=t := raw_lifted_charge hq hqo hr.one_lt hrq hd ht hUnit
  refine ⟨H,H,U,by unfold H; exact pow_pos hr.pos _,hpr.pow_right _,hqR.pow_right _,hpr.pow_right _,
    hFD,hUc,?_⟩
  rw [hσ,hU,hP,hQ]

#print axioms two_prime_split
#print axioms raw_lifted_charge
#print axioms prime_power_buffer

theorem G_div_iff_power_order {p q k A : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q) :
    q^k∣G p A ↔ orderOf (p:ZMod (q^k))∣A := by
  have hpd : 0<p-1 := by have := hp.one_lt; omega
  have hqpd : ¬q∣p-1 := fun h => by have := Nat.le_of_dvd hpd h; omega
  have hc : (q^k).Coprime (p-1) :=
    (hq.coprime_iff_not_dvd.mpr hqpd).pow_left k
  have he : q^k∣G p A ↔ q^k∣p^A-1 := by
    rw [←G_sub_one p A (by have := hp.one_lt; omega)]
    constructor
    · intro h; exact dvd_mul_of_dvd_right h _
    · intro h; exact hc.dvd_of_dvd_mul_left h
  rw [he,←ZMod.natCast_eq_zero_iff,orderOf_dvd_iff_pow_eq_one]
  rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos hp.pos _)),Nat.cast_pow,Nat.cast_one,sub_eq_zero]

theorem nilpotent_linear_pow {R : Type} [CommRing R] (z : R) (hz : z*z=0) (n : ℕ) :
    (1+z)^n=1+(n:R)*z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    calc
      _ = 1+(n+1:R)*z+(n:R)*(z*z) := by ring
      _ = _ := by rw [hz,mul_zero,add_zero]

theorem both_source_bases_nonunit_square {q : ℕ} (hq : q.Prime) (hq3 : 3≤q) :
    (¬q^2∣(q+1)^(q-1)-1) ∧ (¬q^2∣(q-1)^(q-1)-1) := by
  let z : ZMod (q^2) := q
  have hz : z*z=0 := by
    have h : ((↑(q^2):ZMod (q^2)))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    simpa only [z,Nat.cast_pow,pow_two,Nat.cast_mul] using h
  have hp1 : 0<q-1 := by omega
  have hq1 : 1≤q := by omega
  have hzN : ¬((↑(q-1):ZMod (q^2))*z=0) := by
    intro h
    change (↑(q-1):ZMod (q^2))*(q:ZMod (q^2))=0 at h
    rw [←Nat.cast_mul] at h
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
    rw [pow_two,mul_comm (q-1)] at hd
    have he := (Nat.mul_dvd_mul_iff_left hq.pos).mp hd
    have hle := Nat.le_of_dvd hp1 he
    omega
  have hEven : Even (q-1) := by
    have ho : q%2=1 := by rcases hq.eq_two_or_odd with h|h <;> omega
    exact even_iff_two_dvd.mpr (by omega)
  constructor
  · intro h
    have hx : 1≤(q+1)^(q-1) := Nat.succ_le_of_lt (pow_pos (by omega) _)
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [Nat.cast_sub hx,Nat.cast_pow,Nat.cast_add,Nat.cast_one,sub_eq_zero] at hh
    change (z+1)^(q-1)=1 at hh
    rw [add_comm z 1,nilpotent_linear_pow z hz] at hh
    exact hzN (add_left_cancel (by simpa only [add_zero] using hh :
      1+(↑(q-1):ZMod (q^2))*z=1+0))
  · intro h
    have hx : 1≤(q-1)^(q-1) := Nat.succ_le_of_lt (pow_pos hp1 _)
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [Nat.cast_sub hx,Nat.cast_pow,Nat.cast_one,sub_eq_zero] at hh
    have he : (↑(q-1):ZMod (q^2))=-(1+(-z)) := by
      rw [Nat.cast_sub hq1,Nat.cast_one]
      change z-1=-(1+-z)
      ring
    have hneg : (-z)*(-z)=0 := by rw [neg_mul_neg,hz]
    rw [he,hEven.neg_pow,nilpotent_linear_pow (-z) hneg] at hh
    have h0 : (↑(q-1):ZMod (q^2))*(-z)=0 :=
      add_left_cancel (by simpa only [add_zero] using hh :
        1+(↑(q-1):ZMod (q^2))*(-z)=1+0)
    exact hzN (by simpa using h0)

theorem unit_source_prime {q F : ℕ} (_hq : q.Prime) (hF : 0<F)
    (hbad : ¬q^2∣F^(q-1)-1) :
    ∃ r : ℕ, r.Prime ∧ r∣F ∧ ¬q^2∣r^(q-1)-1 := by
  by_contra! hh
  have hList (l : List ℕ) (he : ∀ r ∈ l, r.Prime ∧ r∣F) :
      ((l.prod:ℕ):ZMod (q^2))^(q-1)=1 := by
    induction l with
    | nil => simp
    | cons r rs ih =>
      have hr := he r (by simp)
      have hhr : q^2∣r^(q-1)-1 := hh r hr.1 hr.2
      have hhR := (ZMod.natCast_eq_zero_iff _ _).mpr hhr
      have hx : 1≤r^(q-1) := Nat.succ_le_of_lt (pow_pos hr.1.pos _)
      rw [Nat.cast_sub hx,Nat.cast_pow,Nat.cast_one,sub_eq_zero] at hhR
      have hs := ih (fun r h => he r (by simp [h]))
      rw [List.prod_cons,Nat.cast_mul,mul_pow,hhR,hs,mul_one]
  have he := hList F.primeFactorsList (fun _ h =>
    ⟨Nat.prime_of_mem_primeFactorsList h,Nat.dvd_of_mem_primeFactorsList h⟩)
  rw [Nat.prod_primeFactorsList (Nat.ne_of_gt hF)] at he
  apply hbad
  have hf : 1≤F^(q-1) := Nat.succ_le_of_lt (pow_pos hF _)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub hf,Nat.cast_pow,Nat.cast_one,he,sub_self]

#print axioms G_div_iff_power_order
#print axioms both_source_bases_nonunit_square
#print axioms unit_source_prime

theorem source_helper {p q : ℕ} (hp : p.Prime) (hp2 : p.Coprime 2) (hq : q.Prime)
    (hpq : p<q) :
    ∃ r : ℕ, r.Prime ∧ r<q ∧ p.Coprime r ∧ (r∣q-1 ∨ r∣q+1) ∧ ¬q^2∣r^(q-1)-1 := by
  have hq3 : 3≤q := by have := hp.one_lt; omega
  obtain ⟨hPlus,hMinus⟩ := both_source_bases_nonunit_square hq hq3
  by_cases hpQ : p∣q-1
  · obtain ⟨r,hr,hd,hrq⟩ := unit_source_prime hq (show 0<q+1 by omega) hPlus
    have hpPlus : ¬p∣q+1 := by
      intro h
      have h2 := Nat.dvd_sub h hpQ
      have he : q+1-(q-1)=2 := by omega
      rw [he] at h2
      exact (hp.coprime_iff_not_dvd.mp hp2) h2
    have hsmall : r<q := by
      rcases hr.eq_two_or_odd with h|h
      · omega
      · have hr2 : ¬2∣r := by
          intro hD
          have hh := Nat.mod_eq_zero_of_dvd hD
          omega
        have h2r : (2:ℕ).Coprime r :=
          Nat.prime_two.coprime_iff_not_dvd.mpr hr2
        have hqO : q%2=1 := by rcases hq.eq_two_or_odd with h|h <;> omega
        have hqE : 2∣q+1 := by omega
        have hh := Nat.le_of_dvd (show 0<q+1 by omega) (h2r.mul_dvd_of_dvd_of_dvd hqE hd)
        have hrP := hr.one_lt
        omega
    exact ⟨r,hr,hsmall,hp.coprime_iff_not_dvd.mpr (fun h => hpPlus (h.trans hd)),Or.inr hd,hrq⟩
  · obtain ⟨r,hr,hd,hrq⟩ := unit_source_prime hq (show 0<q-1 by omega) hMinus
    have hsmall := Nat.le_of_dvd (show 0<q-1 by omega) hd
    exact ⟨r,hr,by omega,hp.coprime_iff_not_dvd.mpr (fun h => hpQ (h.trans hd)),Or.inl hd,hrq⟩

theorem source_square_mod {r q : ℕ} (hr : r.Prime) (hq : 0<q)
    (h : r∣q-1 ∨ r∣q+1) : q^2%r=1 := by
  have hZ : q^2-1=(q+1)*(q-1) := by
    have h' : (q+1)*(q-1)=(q+1)*q-(q+1) := by rw [Nat.mul_sub_left_distrib,mul_one]
    rw [h']
    have he : (q+1)*q=q^2+q := by ring
    rw [he]
    omega
  have hD : r∣q^2-1 := by
    rw [hZ]
    exact h.elim (fun hh => dvd_mul_of_dvd_right hh _) (fun hh => dvd_mul_of_dvd_left hh _)
  exact (mod_one_iff_dvd_sub_one hr.one_lt (pow_pos hq _)).mpr hD

theorem source_common_return {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqo : Odd q) (hpq : p<q)
    (hr : r.Prime) (hrq : r<q) (hpr : p.Coprime r)
    (hBad : ¬q^2∣r^(q-1)-1) :
    (r^((q-1)*(p-1))-1).factorization q=1 ∧ r^((q-1)*(p-1))%p=1 := by
  have hp1 : 0<p-1 := by have := hp.one_lt; omega
  have hq1 : 0<q-1 := by have := hq.one_lt; omega
  have hx : 1<r^(q-1) := by simpa using Nat.pow_lt_pow_left hr.one_lt (Nat.ne_of_gt hq1)
  have hQx : ¬q∣r^(q-1) := fun h => (not_le_of_gt hrq) (Nat.le_of_dvd hr.pos (hq.dvd_of_dvd_pow h))
  have hQ1 : q∣r^(q-1)-1 := natural_fermat hq hr.pos
    (fun h => (not_le_of_gt hrq) (Nat.le_of_dvd hr.pos h))
  have hF0 : r^(q-1)-1≠0 := by omega
  have h1 : 1≤(r^(q-1)-1).factorization q := (hq.pow_dvd_iff_le_factorization (k:=1) hF0).mp
    (by simpa using hQ1)
  have h2 : ¬2≤(r^(q-1)-1).factorization q :=
    (not_congr (hq.pow_dvd_iff_le_factorization (k:=2) hF0)).mp hBad
  have hRest : (p-1).factorization q=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd hp1 h; omega)
  constructor
  · rw [pow_mul,lte_pow_sub_one hq hqo hx hQ1 hQx (Nat.ne_of_gt hp1),hRest,add_zero]
    omega
  · have hh : p∣r^(p-1)-1 := natural_fermat hp hr.pos (hp.coprime_iff_not_dvd.mp hpr)
    have he : (p-1)∣(q-1)*(p-1) := dvd_mul_left _ _
    have hD := hh.trans (Nat.pow_sub_one_dvd_pow_sub_one r he)
    exact (mod_one_iff_dvd_sub_one hp.one_lt (pow_pos hr.pos _)).mpr hD

/-- Universal families: for a given odd pair, one helper prime serves every
capacity. On each certified b progression there is just one possible
exceptional order class of a. -/
theorem universal_two_prime_buffers {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p.Coprime 2) (hpq : p<q) :
    ∃ r : ℕ, r.Prime ∧ r<q ∧ p.Coprime r ∧ (r∣q-1 ∨ r∣q+1) ∧
      ∀ a b k : ℕ, 1≤k →
        2*r^(((q-1)*(p-1))*q^(k-1)-1)∣b+k+1 →
        ¬(orderOf (p:ZMod (q^k))∣
          a+(G q (b+k+1)).factorization p+(G r ((q-1)*(p-1))).factorization p+1) →
        ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  obtain ⟨r,hr,hrq,hpr,hd,hu⟩ := source_helper hp hp2 hq hpq
  have hqodd : Odd q := by
    rcases hq.eq_two_or_odd with h|h
    · have := hp.one_lt; omega
    · exact Nat.odd_iff.mpr h
  obtain ⟨hUnit,hFp⟩ := source_common_return hp hq hqodd hpq hr hrq hpr hu
  have hc := (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hpq)
  have hD : 0<(q-1)*(p-1) := Nat.mul_pos (by have := hq.one_lt; omega) (by have := hp.one_lt; omega)
  refine ⟨r,hr,hrq,hpr,hd,fun a b k _hk hFund hBound => ?_⟩
  apply prime_power_buffer hp hq hqodd hc hr hrq hpr hD hUnit hFp (source_square_mod hr hq.pos hd) hFund
  exact fun h => hBound ((G_div_iff_power_order hp hq hpq).mp h)

#print axioms source_common_return
#print axioms universal_two_prime_buffers

theorem q_source_affine {q : ℕ} (hq : q.Prime) (hq3 : 3≤q) :
    ((↑(q-1):ZMod (q^2))^(q-1)=1+(q:ZMod (q^2))) ∧
    ((↑(q+1):ZMod (q^2))^(q-1)=1-(q:ZMod (q^2))) := by
  let z : ZMod (q^2) := q
  have hz : z*z=0 := by
    have h : ((↑(q^2):ZMod (q^2)))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    simpa only [z,Nat.cast_pow,pow_two,Nat.cast_mul] using h
  have hq1 : 1≤q := by omega
  have hEven : Even (q-1) := by
    have ho : q%2=1 := by rcases hq.eq_two_or_odd with h|h <;> omega
    exact even_iff_two_dvd.mpr (by omega)
  have he : (↑(q-1):ZMod (q^2))=-(1+(-z)) := by
    rw [Nat.cast_sub hq1,Nat.cast_one]
    change z-1=-(1+-z)
    ring
  have he' : (↑(q-1):ZMod (q^2))=z-1 := by rw [Nat.cast_sub hq1,Nat.cast_one]
  have hneg : (-z)*(-z)=0 := by rw [neg_mul_neg,hz]
  constructor
  · rw [he,hEven.neg_pow,nilpotent_linear_pow (-z) hneg]
    change 1+(↑(q-1):ZMod (q^2))*(-z)=1+z
    rw [he']
    linear_combination -hz
  · rw [Nat.cast_add,Nat.cast_one]
    change (z+1)^(q-1)=1-z
    rw [add_comm z 1,nilpotent_linear_pow z hz,he']
    linear_combination hz

theorem five_ge_square_lt_two_pow {q : ℕ} (hq5 : 5≤q) : q^2<2^q := by
  have h (k : ℕ) : (5+k)^2<2^(5+k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      have he : 5+k.succ=(5+k)+1 := by omega
      rw [he,pow_succ (2:ℕ)]
      calc
        _ ≤ 2*(5+k)^2 := by nlinarith only [Nat.zero_le (k^2),Nat.zero_le k]
        _ < _ := by omega
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, q=5+k := ⟨q-5,by omega⟩
  exact h k

/-- There is a good odd source even when the smaller target prime is 2:
the Fermat-quotient signs of q-1 and q+1 are opposite. -/
theorem odd_source_helper {q : ℕ} (hq : q.Prime) (hq5 : 5≤q) :
    ∃ r : ℕ, r.Prime ∧ r<q ∧ (2:ℕ).Coprime r ∧
      (r∣q-1 ∨ r∣q+1) ∧ ¬q^2∣r^(q-1)-1 := by
  by_contra! hbad
  have hqO : q%2=1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have hMinus : 0<q-1 := by omega
  have hPlus : 0<q+1 := by omega
  obtain ⟨u,A,hA,hA2⟩ := extract Nat.prime_two (Nat.ne_of_gt hMinus)
  obtain ⟨v,B,hB,hB2⟩ := extract Nat.prime_two (Nat.ne_of_gt hPlus)
  have hA0 : 0<A := by
    by_contra! h
    have hh : A=0 := by omega
    simp [hh] at hA
    omega
  have hB0 : 0<B := by
    by_contra! h
    have hh : B=0 := by omega
    simp [hh] at hB
  have hu : 0<u := by
    by_contra! h
    have hu0 : u=0 := by omega
    have hd : 2∣q-1 := by omega
    exact hA2 (by simpa [hA,hu0] using hd)
  have hAq : q^2∣A^(q-1)-1 := by
    by_contra! hh
    obtain ⟨r,hr,hrA,hrq⟩ := unit_source_prime hq hA0 hh
    have hrF : r∣q-1 := by rw [hA]; exact dvd_mul_of_dvd_right hrA _
    have hrS : r<q := by have := Nat.le_of_dvd hMinus hrF; omega
    exact hrq (hbad r hr hrS (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hA2 (h.trans hrA)))
      (Or.inl hrF))
  have hBq : q^2∣B^(q-1)-1 := by
    by_contra! hh
    obtain ⟨r,hr,hrB,hrq⟩ := unit_source_prime hq hB0 hh
    have hrF : r∣q+1 := by rw [hB]; exact dvd_mul_of_dvd_right hrB _
    have hr2 : (2:ℕ).Coprime r := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hB2 (h.trans hrB))
    have hqE : 2∣q+1 := by omega
    have hrS : r<q := by
      have hh := Nat.le_of_dvd hPlus (hr2.mul_dvd_of_dvd_of_dvd hqE hrF)
      omega
    exact hrq (hbad r hr hrS hr2 (Or.inr hrF))
  let z : ZMod (q^2) := q
  let T : ZMod (q^2) := (2:ZMod (q^2))^(q-1)
  have hz : z*z=0 := by
    have h : ((↑(q^2):ZMod (q^2)))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    simpa only [z,Nat.cast_pow,pow_two,Nat.cast_mul] using h
  have hCast {C w X : ℕ} (hC : C=2^w*X) (hX : 0<X) (hf : q^2∣X^(q-1)-1) :
      (C:ZMod (q^2))^(q-1)=T^w := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hf
    rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos hX _)),Nat.cast_pow,Nat.cast_one,sub_eq_zero] at hh
    rw [hC,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,hh,mul_one]
    unfold T
    rw [←pow_mul,←pow_mul,mul_comm w (q-1)]
  obtain ⟨hm,hp⟩ := q_source_affine hq (by omega)
  have hTm : T^u=1+z := (hCast hA hA0 hAq).symm.trans hm
  have hTp : T^v=1-z := (hCast hB hB0 hBq).symm.trans hp
  have he : (1+z)^v=(1+(-z))^u := by
    calc
      (1+z)^v = (T^u)^v := congrArg (fun a : ZMod (q^2) => a^v) hTm.symm
      _ = T^(u*v) := (pow_mul T u v).symm
      _ = T^(v*u) := by rw [mul_comm u v]
      _ = (T^v)^u := pow_mul T v u
      _ = (1+(-z))^u := by rw [hTp,sub_eq_add_neg]
  rw [nilpotent_linear_pow z hz,nilpotent_linear_pow (-z) (by rw [neg_mul_neg,hz])] at he
  have hCastZero : ((↑((u+v)*q):ZMod (q^2)))=0 := by
    rw [Nat.cast_mul,Nat.cast_add]
    change ((u:ZMod (q^2))+(v:ZMod (q^2)))*z=0
    linear_combination he
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hCastZero
  rw [pow_two,mul_comm (u+v)] at hd
  have hsum := (Nat.mul_dvd_mul_iff_left hq.pos).mp hd
  have hge := Nat.le_of_dvd (show 0<u+v by omega) hsum
  have hP : 2^(u+v)≤q^2-1 := by
    have hAm : 2^u∣q-1 := ⟨A,hA⟩
    have hBm : 2^v∣q+1 := ⟨B,hB⟩
    have hh := Nat.mul_dvd_mul hAm hBm
    rw [←pow_add] at hh
    have he : (q-1)*(q+1)=q^2-1 := by
      rw [mul_comm (q-1),Nat.mul_sub_left_distrib,mul_one]
      have hq' : (q+1)*q=q^2+q := by ring
      rw [hq']; omega
    rw [he] at hh
    exact Nat.le_of_dvd (tsub_pos_of_lt (by have : 5^2≤q^2 := Nat.pow_le_pow_left hq5 2; omega)) hh
  have hP' : 2^q≤2^(u+v) := Nat.pow_le_pow_right (by decide) hge
  have hh := five_ge_square_lt_two_pow hq5
  omega

#print axioms odd_source_helper

/-- Applies to *every* prime pair on the two-prime cancellation leaf,
including a smaller target of 2, with one helper prime across all capacities. -/
theorem universal_buffers_except_2_3 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p<q) (hex : ¬(p=2 ∧ q=3)) :
    ∃ r : ℕ, r.Prime ∧ r<q ∧ p.Coprime r ∧ (r∣q-1 ∨ r∣q+1) ∧
      ∀ a b k : ℕ, 1≤k →
        2*r^(((q-1)*(p-1))*q^(k-1)-1)∣b+k+1 →
        ¬(orderOf (p:ZMod (q^k))∣
          a+(G q (b+k+1)).factorization p+(G r ((q-1)*(p-1))).factorization p+1) →
        ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  by_cases hpE : p=2
  · subst p
    have hq5 : 5≤q := by
      by_contra! h
      have hCases : q=3 ∨ q=4 := by omega
      rcases hCases with h|h
      · exact hex ⟨rfl,h⟩
      · rw [h] at hq
        exact (by decide : ¬ Nat.Prime 4) hq
    obtain ⟨r,hr,hrq,hpr,hd,hu⟩ := odd_source_helper hq hq5
    have hqodd : Odd q := by
      rcases hq.eq_two_or_odd with h|h
      · omega
      · exact Nat.odd_iff.mpr h
    obtain ⟨hUnit,hFp⟩ := source_common_return hp hq hqodd hpq hr hrq hpr hu
    have hc := (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hpq)
    have hdPos : 0<(q-1)*(2-1) := Nat.mul_pos (by omega) (by decide)
    refine ⟨r,hr,hrq,hpr,hd,fun a b k _hk hFund hBound => ?_⟩
    apply prime_power_buffer hp hq hqodd hc hr hrq hpr hdPos hUnit hFp
      (source_square_mod hr hq.pos hd) hFund
    exact fun h => hBound ((G_div_iff_power_order hp hq hpq).mp h)
  · exact universal_two_prime_buffers hp hq
      ((Nat.coprime_primes hp Nat.prime_two).mpr hpE) hpq

#print axioms universal_buffers_except_2_3

/-- The possible bad class in the universal family becomes arbitrarily
thin. This elementary bound avoids estimating a multiplicative order. -/
theorem order_gt_capacity {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (hk : 0<k) : k<orderOf (p:ZMod (q^k)) := by
  let n := q^k
  have hn0 : n≠0 := pow_ne_zero _ (Nat.ne_of_gt hq.pos)
  letI : NeZero n := ⟨hn0⟩
  have hc : p.Coprime n := ((Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hpq)).pow_right k
  let u := ZMod.unitOfCoprime p hc
  have hu : (u:ZMod n)=p := ZMod.coe_unitOfCoprime p hc
  have hOrd : 0<orderOf (p:ZMod n) := by rw [←hu,orderOf_units]; exact orderOf_pos u
  let d := orderOf (p:ZMod n)
  have hd : 0<d := hOrd
  have hDiv : q^k∣G p d := (G_div_iff_power_order hp hq hpq).mpr (dvd_refl _)
  have hd' : q^k∣p^d-1 := G_sub_one p d (by have := hp.one_lt; omega) ▸
    dvd_mul_of_dvd_right hDiv _
  have hpos : 0<p^d-1 := by
    have h := Nat.pow_lt_pow_left hp.one_lt (Nat.ne_of_gt hd)
    simp only [one_pow] at h
    omega
  have hle := Nat.le_of_dvd hpos hd'
  by_contra! hh
  have he : p^d≤p^k := Nat.pow_le_pow_right hp.pos hh
  have hf : p^k<q^k := Nat.pow_lt_pow_left hpq (Nat.ne_of_gt hk)
  omega

theorem G_lift_charge_p {p r d : ℕ} (hp : p.Prime) (hr : r.Prime) (hd : 0<d)
    (hpr : p.Coprime r) (hOne : r^d%p=1) (hEven : Even d) :
    (G r (d*p)).factorization p=(G r d).factorization p+1 := by
  have hx : 1<r^d := by simpa using Nat.pow_lt_pow_left hr.one_lt (Nat.ne_of_gt hd)
  have hDiv : p∣r^d-1 := (mod_one_iff_dvd_sub_one hp.one_lt (pow_pos hr.pos _)).mp hOne
  have hD : G (r^d) p≠0 := Nat.ne_of_gt (Gpos _ _ hp.pos)
  have hg0 : G r d≠0 := Nat.ne_of_gt (Gpos _ _ hd)
  have hv : (G (r^d) p).factorization p=1 := by
    rcases hp.eq_two_or_odd with he|ho
    · subst p
      have hOdd : r%2=1 := by
        have hno : r%2≠0 := fun h => (Nat.prime_two.coprime_iff_not_dvd.mp hpr) (Nat.dvd_of_mod_eq_zero h)
        omega
      have hSq : r^2%4=1 := by
        have hr4 : r%4<4 := Nat.mod_lt _ (by decide)
        have hodd4 : (r%4)%2=1 := (Nat.mod_mod_of_dvd r (by decide : 2∣4)).trans hOdd
        have hc : r%4=1 ∨ r%4=3 := by omega
        rw [Nat.pow_mod]
        rcases hc with h|h <;> rw [h]
      obtain ⟨e,he⟩ := even_iff_two_dvd.mp hEven
      have hX4 : r^d%4=1 := by
        rw [he,pow_mul,Nat.pow_mod,hSq,one_pow]
        decide
      have hG : G (r^d) 2=r^d+1 := by simp [G,Finset.sum_range_succ,Nat.add_comm]
      have hG4 : G (r^d) 2 % 4=2 := by rw [hG,Nat.add_mod,hX4]
      have hG2 : G (r^d) 2 % 2=0 := by
        rw [←Nat.mod_mod_of_dvd (G (r^d) 2) (by decide : 2∣4),hG4]
      have h1 := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) hD).mp
        (by simpa using (Nat.dvd_of_mod_eq_zero hG2))
      have h2 : ¬2≤(G (r^d) 2).factorization 2 := by
        intro h
        have hh := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hD).mpr h
        change 4∣G (r^d) 2 at hh
        have he := Nat.mod_eq_zero_of_dvd hh
        omega
      omega
    · have hlo : Odd p := Nat.odd_iff.mpr ho
      have hP := lte_pow_sub_one hp hlo hx hDiv
        (fun h => (hp.coprime_iff_not_dvd.mp hpr) (hp.dvd_of_dvd_pow h)) (Nat.ne_of_gt hp.pos)
      rw [←G_sub_one _ _ (by omega),
        Nat.factorization_mul (show r^d-1≠0 by omega) hD,Finsupp.add_apply,hp.factorization_self] at hP
      omega
  rw [G_times,Nat.factorization_mul hg0 hD,Finsupp.add_apply,hv]

theorem q_unit_charge_mul_p {p q r d : ℕ} (hp : p.Prime) (hq : q.Prime) (hqOdd : Odd q)
    (hpq : p<q) (hr : 1<r) (hrq : r<q) (hd : 0<d)
    (hUnit : (r^d-1).factorization q=1) :
    (r^(d*p)-1).factorization q=1 := by
  have hx : 1<r^d := by simpa using Nat.pow_lt_pow_left hr (Nat.ne_of_gt hd)
  have hv : q∣r^d-1 := by
    have h := (hq.pow_dvd_iff_le_factorization (k:=1) (show r^d-1≠0 by omega)).mpr (by rw [hUnit])
    simpa using h
  have hNot : ¬q∣r^d := fun h => (not_le_of_gt hrq)
    (Nat.le_of_dvd (show 0<r by omega) (hq.dvd_of_dvd_pow h))
  have hP0 : p.factorization q=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (not_le_of_gt hpq) (Nat.le_of_dvd hp.pos h))
  rw [pow_mul,lte_pow_sub_one hq hqOdd hx hv hNot (Nat.ne_of_gt hp.pos),hUnit,hP0,add_zero]

/-- A common sufficiently divisible source funds both adjacent p charges.
Consequently the same three primes cover an entire b progression, all a,
for any chosen delay capacity. -/
theorem pair_two_menus_all_a {p q r d a b k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p<q) (hqOdd : Odd q)
    (hr : r.Prime) (hrq : r<q) (hpr : p.Coprime r) (hd : 0<d) (hed : Even d)
    (hUnit : (r^d-1).factorization q=1) (hOne : r^d%p=1) (hSq : q^2%r=1)
    (hk : 0<k) (hFund : 2*r^((d*p)*q^(k-1)-1)∣b+k+1) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  have hpqc := (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hpq)
  have hOne' : r^(d*p)%p=1 := by
    rw [pow_mul,Nat.pow_mod,hOne,one_pow,Nat.mod_eq_of_lt hp.one_lt]
  have hUnit' := q_unit_charge_mul_p hp hq hqOdd hpq hr.one_lt hrq hd hUnit
  have hj := G_lift_charge_p hp hr hd hpr hOne hed
  have hE : d*q^(k-1)-1≤(d*p)*q^(k-1)-1 := by
    have hdp : d≤d*p := by simpa using Nat.mul_le_mul_left d (show 1≤p by have := hp.one_lt; omega)
    have he := Nat.mul_le_mul_right (q^(k-1)) hdp
    omega
  have hFund0 : 2*r^(d*q^(k-1)-1)∣b+k+1 :=
    (Nat.mul_dvd_mul (dvd_refl 2) (pow_dvd_pow r hE)).trans hFund
  by_cases h : q^k∣G p (a+(G q (b+k+1)).factorization p+(G r d).factorization p+1)
  · have hNot : ¬q^k∣G p (a+(G q (b+k+1)).factorization p+(G r (d*p)).factorization p+1) := by
      intro h'
      have hQ : q∣q^k := dvd_pow_self _ (Nat.ne_of_gt hk)
      have e := next_quiet hq (hq.coprime_iff_not_dvd.mp hpqc.symm) (hQ.trans h)
      apply e
      have hl : a+(G q (b+k+1)).factorization p+(G r (d*p)).factorization p+1=
          a+(G q (b+k+1)).factorization p+(G r d).factorization p+1+1 := by
        rw [hj]; omega
      rw [hl] at h'
      exact hQ.trans h'
    exact prime_power_buffer hp hq hqOdd hpqc hr hrq hpr (Nat.mul_pos hd hp.pos) hUnit' hOne' hSq hFund hNot
  · exact prime_power_buffer hp hq hqOdd hpqc hr hrq hpr hd hUnit hOne hSq hFund0 h

#print axioms order_gt_capacity
#print axioms pair_two_menus_all_a

theorem all_a_shifted_family {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p<q) (hex : ¬(p=2 ∧ q=3)) :
    ∃ r : ℕ, r.Prime ∧ r<q ∧ p.Coprime r ∧ (r∣q-1 ∨ r∣q+1) ∧
      ∀ a b k : ℕ, 0<k →
        2*r^((((q-1)*(p-1))*p)*q^(k-1)-1)∣b+k+1 →
        ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  have hq5 : 5≤q := by
    by_contra! h
    have hCases : q=3 ∨ q=4 := by have := hp.one_lt; omega
    rcases hCases with h|h
    · exact hex ⟨by have := hp.one_lt; omega,h⟩
    · rw [h] at hq
      exact (by decide : ¬ Nat.Prime 4) hq
  have hsource : ∃ r : ℕ, r.Prime ∧ r<q ∧ p.Coprime r ∧ (r∣q-1 ∨ r∣q+1) ∧
      ¬q^2∣r^(q-1)-1 := by
    by_cases h2 : p=2
    · simpa [h2] using odd_source_helper hq hq5
    · exact source_helper hp ((Nat.coprime_primes hp Nat.prime_two).mpr h2) hq hpq
  obtain ⟨r,hr,hrq,hpr,hd,hNon⟩ := hsource
  have hqo : q%2=1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have hqodd : Odd q := Nat.odd_iff.mpr hqo
  obtain ⟨hUnit,hOne⟩ := source_common_return hp hq hqodd hpq hr hrq hpr hNon
  have hD : 0<(q-1)*(p-1) := Nat.mul_pos (by omega) (by have := hp.one_lt; omega)
  have he : Even ((q-1)*(p-1)) :=
    even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (show 2∣q-1 by omega) _)
  exact ⟨r,hr,hrq,hpr,hd,fun a b k hk hFund =>
    pair_two_menus_all_a hp hq hpq hqodd hr hrq hpr hD he hUnit hOne
      (source_square_mod hr hq.pos hd) hk hFund⟩

/-- Full infinite a-fibres in every b residue class. The constructed witnesses
use only the two target primes and the single helper chosen for the pair. -/
theorem all_a_fibres_in_every_b_progression {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p<q) (hex : ¬(p=2 ∧ q=3)) :
    ∃ r : ℕ, r.Prime ∧ r<q ∧ p.Coprime r ∧
      ∀ R s : ℕ, 0<R → ∃ b0 stride : ℕ, 0<stride ∧ b0%R=s%R ∧
      ∀ a n : ℕ, ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^(b0+n*stride) := by
  obtain ⟨r,hr,hrq,hpr,_,hall⟩ := all_a_shifted_family hp hq hpq hex
  refine ⟨r,hr,hrq,hpr,fun R s hR => ?_⟩
  let k := R-(s+1)%R
  let M := 2*r^((((q-1)*(p-1))*p)*q^(k-1)-1)
  let u := (s+1)/R+1
  let b0 := s+R*(M*u-u)
  let stride := R*M
  have hk : 0<k := by dsimp [k]; have := Nat.mod_lt (s+1) hR; omega
  have hM : 0<M := Nat.mul_pos (by decide) (pow_pos hr.pos _)
  have hmU : u≤M*u := by
    simpa using Nat.mul_le_mul_right u (show 1≤M by omega)
  have hPeriod : 0<stride := by dsimp [stride]; positivity
  have hs : s+k+1=R*u := by
    dsimp [k,u]
    have hm := Nat.mod_add_div (s+1) R
    have hlt := Nat.mod_lt (s+1) hR
    rw [Nat.mul_succ]
    omega
  have hbMod : b0%R=s%R := by
    dsimp [b0]
    rw [Nat.add_mul_mod_self_left]
  refine ⟨b0,stride,hPeriod,hbMod,fun a n => ?_⟩
  apply hall a (b0+n*stride) k hk
  have he : b0+n*stride+k+1=R*(M*u-u)+n*stride+(s+k+1) := by dsimp [b0]; omega
  rw [he,hs]
  have he' : R*(M*u-u)+n*stride+R*u = stride*(u+n) := by
    dsimp [stride]
    have h' : R*(M*u-u)+R*u=R*(M*u) := by
      rw [←Nat.mul_add,Nat.sub_add_cancel hmU]
    calc
      _ = (R*(M*u-u)+R*u)+n*(R*M) := by ring
      _ = _ := by rw [h']; ring
  rw [he',show stride=R*M from rfl]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

#print axioms all_a_shifted_family
#print axioms all_a_fibres_in_every_b_progression
end ChargeArithmetic
