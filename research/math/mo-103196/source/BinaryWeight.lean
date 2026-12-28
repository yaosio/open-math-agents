import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

open Polynomial Finset
open scoped BigOperators

namespace BinaryWeight

abbrev P := (ZMod 2)[X]
def weight (p : P) : ℕ := p.support.card

private lemma one_of_nonzero (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (h rfl).elim
  · rfl

theorem eval_one_weight (p : P) : p.eval 1 = (weight p : ZMod 2) := by
  rw [Polynomial.eval_eq_sum]
  unfold Polynomial.sum weight
  calc
    ∑ e ∈ p.support, p.coeff e * (1 : ZMod 2)^e =
        ∑ e ∈ p.support, (1 : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [one_of_nonzero _ (Polynomial.mem_support_iff.mp hi)]
    _ = _ := by simp

theorem even_weight_of_eval_zero (p : P) (h : p.eval 1 = 0) : Even (weight p) :=
  ZMod.natCast_eq_zero_iff_even.mp ((eval_one_weight p).symm.trans h)

theorem weight_two_or_more (p : P) (hp : p ≠ 0) (h : p.eval 1 = 0) : 2 ≤ weight p := by
  obtain ⟨k,hk⟩ := even_weight_of_eval_zero p h
  have hpos : 0 < weight p := Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hp)
  omega

theorem even_product_lower (f g p : P) (hf : f ≠ 0) (hg : g ≠ 0) (hp : p ≠ 0)
    (hfe : f.eval 1 = 0) (hge : g.eval 1 = 0) :
    4 ≤ weight (f*p) + weight (g*p) := by
  have h1 := weight_two_or_more (f*p) (mul_ne_zero hf hp) (by simp [hfe])
  have h2 := weight_two_or_more (g*p) (mul_ne_zero hg hp) (by simp [hge])
  omega

theorem binomial_weight (a b : ℕ) (hab : a ≠ b) :
    weight ((X : P)^a + X^b) = 2 := by
  have hs : (((X : P)^a + X^b).support) = {a,b} := by
    ext i
    rw [Polynomial.mem_support_iff]
    simp only [Polynomial.coeff_add,Polynomial.coeff_X_pow,Finset.mem_insert,Finset.mem_singleton]
    by_cases h : i = a
    · subst i
      simp [hab]
    · by_cases h' : i = b
      · subst i
        simp [hab.symm]
      · simp [h,h']
  unfold weight
  rw [hs,Finset.card_pair hab]

private theorem neg_one_eq_one : -(1 : P) = 1 := by
  ext i
  rw [Polynomial.coeff_neg]
  exact ZMod.neg_eq_self_mod_two _

private theorem poly_add_self (p : P) : p + p = 0 := by
  ext i
  rw [Polynomial.coeff_add,Polynomial.coeff_zero]
  have h := ZMod.neg_eq_self_mod_two (p.coeff i)
  conv_lhs => rhs; rw [← h]
  exact add_neg_cancel _

noncomputable def geom (n k : ℕ) : P := ∑ i ∈ Finset.range k, ((X : P)^n)^i

theorem geom_identity (n k : ℕ) :
    (1+(X : P)^n)*geom n k = 1+X^(n*k) := by
  unfold geom
  have h := mul_geom_sum ((X : P)^n) k
  rw [sub_eq_add_neg,neg_one_eq_one,sub_eq_add_neg,neg_one_eq_one,← pow_mul] at h
  simpa [add_comm] using h

theorem exceptional_witness (n k e : ℕ) (hn : 0 < n) (hk : 2 ≤ k) :
    ∃ p : P, p ≠ 0 ∧
      weight ((1+X^n)*p) = 2 ∧
      weight ((X^e*((1+X^n)*(1+X^(n*k))))*p) = 2 := by
  let p := geom n k
  have pos : 0 < n*k := Nat.mul_pos hn (by omega)
  have hgeom : (1+(X : P)^n)*p = 1+X^(n*k) := geom_identity n k
  have hw : weight ((1+X^n)*p) = 2 := by
    rw [hgeom]
    simpa using binomial_weight 0 (n*k) (by omega)
  have hp : p ≠ 0 := by
    intro h
    rw [h,mul_zero] at hw
    simp [weight] at hw
  refine ⟨p,hp,hw,?_⟩
  have prod : (X^e*((1+(X : P)^n)*(1+X^(n*k))))*p =
      X^e*((1+X^(n*k))*(1+X^(n*k))) := by
    calc
      _ = X^e*(((1+X^n)*p)*(1+X^(n*k))) := by ac_rfl
      _ = _ := by rw [hgeom]
  rw [prod]
  have sq : (1+(X : P)^(n*k))*(1+X^(n*k)) = 1+X^(n*k+n*k) := by
    rw [add_mul,one_mul,mul_add,mul_one,← pow_add]
    calc
      _ = (1+(X : P)^(n*k+n*k))+(X^(n*k)+X^(n*k)) := by ac_rfl
      _ = _ := by rw [poly_add_self,add_zero]
  rw [sq,mul_add,mul_one,← pow_add]
  exact binomial_weight e (e+(n*k+n*k)) (by omega)

private theorem degree_binary_binomial (m : ℕ) :
    (1+(X : P)^m).natDegree = m := by
  rw [add_comm,← Polynomial.C_1,Polynomial.natDegree_X_pow_add_C]

theorem binomial_dvd_iff (m n : ℕ) (hm : 0 < m) :
    (1+(X : P)^m) ∣ (1+X^n) ↔ m ∣ n := by
  constructor
  · intro hn
    let q := n / m
    let r := n % m
    have decomp : m*q+r=n := by
      dsimp [q,r]
      exact Nat.div_add_mod n m
    have small : r < m := Nat.mod_lt n hm
    have hq : (1+(X : P)^m) ∣ (1+X^(m*q)) :=
      ⟨geom m q,(geom_identity m q).symm⟩
    have hd := dvd_add hn (dvd_mul_of_dvd_left hq ((X : P)^r))
    have addEq : (1+(X : P)^n) + (1+X^(m*q))*X^r = 1+X^r := by
      rw [add_mul,one_mul,←pow_add,decomp]
      calc
        _ = (1+(X : P)^r)+(X^n+X^n) := by ac_rfl
        _ = _ := by rw [poly_add_self,add_zero]
    rw [addEq] at hd
    have hr : r=0 := by
      by_contra h
      have hw : weight (1+(X : P)^r) = 2 := by
        simpa using binomial_weight 0 r (by omega)
      have hnon : 1+(X : P)^r ≠ 0 := by
        intro he
        rw [he] at hw
        simp [weight] at hw
      have hh := Polynomial.natDegree_le_of_dvd hd hnon
      rw [degree_binary_binomial,degree_binary_binomial] at hh
      omega
    exact Nat.dvd_of_mod_eq_zero hr
  · rintro ⟨k,rfl⟩
    exact ⟨geom m k,(geom_identity m k).symm⟩

private theorem exists_binomial_of_weight_two (p : P) (hw : weight p = 2) :
    ∃ a b : ℕ, a < b ∧ p = (X : P)^a + X^b := by
  obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp hw
  have aux (x y : ℕ) (hx : p.support = {x,y}) (hne : x ≠ y) :
      p = (X : P)^x + X^y := by
    ext i
    rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_X_pow]
    by_cases h : i = x
    · subst i
      have hm : x ∈ p.support := by rw [hx]; simp
      simp [hne,one_of_nonzero _ (Polynomial.mem_support_iff.mp hm)]
    · by_cases h' : i = y
      · subst i
        have hm : y ∈ p.support := by rw [hx]; simp
        simp [hne.symm,one_of_nonzero _ (Polynomial.mem_support_iff.mp hm)]
      · have hm : i ∉ p.support := by rw [hx]; simp [h,h']
        simp [h,h',Polynomial.notMem_support_iff.mp hm]
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a,b,h,aux a b hs hab⟩
  · refine ⟨b,a,h,aux b a ?_ hab.symm⟩
    rw [hs,Finset.pair_comm]

private theorem trail_binomial (a b : ℕ) (hab : a < b) :
    (((X : P)^a + X^b).natTrailingDegree) = a := by
  have ha : (((X : P)^a + X^b).coeff a) ≠ 0 := by
    simp [Polynomial.coeff_add,Polynomial.coeff_X_pow,hab.ne]
  have hn : (X : P)^a + X^b ≠ 0 := by
    intro h; rw [h,Polynomial.coeff_zero] at ha; exact ha rfl
  apply le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero ha)
  apply Polynomial.le_natTrailingDegree hn
  intro i hi
  have h1 : i ≠ a := hi.ne
  have h2 : i ≠ b := (hi.trans hab).ne
  simp [Polynomial.coeff_add,Polynomial.coeff_X_pow,h1,h2]

private theorem binomial_ne_zero (n : ℕ) (hn : 0 < n) :
    1+(X : P)^n ≠ 0 := by
  intro h
  have hw : weight (1+(X : P)^n) = 2 := by
    simpa using binomial_weight 0 n (by omega)
  rw [h] at hw
  simp [weight] at hw

theorem geometric_quotient (n : ℕ) (hn : 0 < n) (p : P) (hp : p ≠ 0)
    (hw : weight ((1+X^n)*p) = 2) :
    ∃ a k : ℕ, 0 < k ∧ p = X^a * geom n k := by
  obtain ⟨a,b,hab,he⟩ := exists_binomial_of_weight_two ((1+X^n)*p) hw
  have ht := Polynomial.natTrailingDegree_mul (binomial_ne_zero n hn) hp
  have hf : (1+(X : P)^n).natTrailingDegree = 0 := by
    simpa using trail_binomial 0 n hn
  rw [he,trail_binomial a b hab,hf,zero_add] at ht
  have hd : (X : P)^a ∣ p := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
    omega
  obtain ⟨q,hq⟩ := hd
  have hqprod : (1+(X : P)^n)*q = 1+X^(b-a) := by
    apply mul_left_cancel₀ (pow_ne_zero a Polynomial.X_ne_zero)
    calc
      _ = (1+(X : P)^n)*p := by rw [hq]; ac_rfl
      _ = _ := he
      _ = _ := by rw [mul_add,mul_one,←pow_add,Nat.add_sub_of_le hab.le]
  obtain ⟨k,hk⟩ := (binomial_dvd_iff n (b-a) hn).mp ⟨q,hqprod.symm⟩
  have hkpos : 0 < k := by
    by_contra h
    have h0 : k=0 := by omega
    rw [h0,mul_zero] at hk
    omega
  refine ⟨a,k,hkpos,?_⟩
  rw [hq]
  congr 1
  apply mul_left_cancel₀ (binomial_ne_zero n hn)
  rw [hqprod,geom_identity,hk]

private theorem support_shift (a : ℕ) (p : P) : (((X : P)^a*p).support) = p.support.image (fun i => i+a) := by
    ext i
    rw [Polynomial.mem_support_iff,Polynomial.coeff_X_pow_mul',Finset.mem_image]
    by_cases h : a ≤ i
    · rw [if_pos h]
      constructor
      · intro hc
        exact ⟨i-a,Polynomial.mem_support_iff.mpr hc,by omega⟩
      · rintro ⟨j,hj,he⟩
        have eq : j=i-a := by omega
        rw [← eq]
        exact Polynomial.mem_support_iff.mp hj
    · rw [if_neg h]
      constructor
      · simp
      · rintro ⟨j,_,hj⟩
        omega
theorem weight_shift (a : ℕ) (p : P) : weight (X^a*p) = weight p := by
  unfold weight
  rw [support_shift,Finset.card_image_of_injective]
  exact fun x y h => Nat.add_right_cancel h

theorem weight_expand (n : ℕ) (hn : 0 < n) (p : P) :
    weight (Polynomial.expand (ZMod 2) n p) = weight p := by
  have hs : (Polynomial.expand (ZMod 2) n p).support = p.support.image (fun i => i*n) := by
    ext i
    rw [Polynomial.mem_support_iff,Polynomial.coeff_expand hn,Finset.mem_image]
    by_cases h : n ∣ i
    · rw [if_pos h]
      constructor
      · intro hc
        exact ⟨i/n,Polynomial.mem_support_iff.mpr hc,Nat.div_mul_cancel h⟩
      · rintro ⟨j,hj,he⟩
        rw [← he,Nat.mul_div_cancel _ hn]
        exact Polynomial.mem_support_iff.mp hj
    · rw [if_neg h]
      constructor
      · simp
      · rintro ⟨j,_,he⟩
        exact (h ⟨j,by rw [← he,mul_comm]⟩).elim
  unfold weight
  rw [hs,Finset.card_image_of_injective]
  intro x y h
  exact (Nat.mul_right_cancel_iff hn).mp h

theorem geom_expand (n k : ℕ) :
    geom n k = Polynomial.expand (ZMod 2) n (geom 1 k) := by
  simp [geom,map_sum,map_pow]

private theorem geom_nonzero (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    geom n k ≠ 0 := by
  intro h
  have he := geom_identity n k
  rw [h,mul_zero] at he
  exact binomial_ne_zero (n*k) (Nat.mul_pos hn hk) he.symm

private theorem geom_one_degree (k : ℕ) (hk : 0 < k) :
    (geom 1 k).natDegree = k-1 := by
  have h := congrArg Polynomial.natDegree (geom_identity 1 k)
  rw [Polynomial.natDegree_mul (binomial_ne_zero 1 (by decide))
    (geom_nonzero 1 k (by decide) hk),degree_binary_binomial,degree_binary_binomial,one_mul] at h
  omega

private theorem normalize (p : P) (hp : p ≠ 0) :
    ∃ e : ℕ, ∃ q : P, p = X^e*q ∧ q.coeff 0 = 1 := by
  let e := p.natTrailingDegree
  have hd : (X : P)^e ∣ p := by
    apply Polynomial.X_pow_dvd_iff.mpr
    exact fun i hi => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
  obtain ⟨q,hq⟩ := hd
  refine ⟨e,q,hq,one_of_nonzero _ ?_⟩
  have he : p.coeff e ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp
  rw [hq] at he
  have h := Polynomial.coeff_X_pow_mul q e 0
  rw [zero_add] at h
  rw [h] at he
  exact he

private theorem geom_coeff_zero (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (geom n k).coeff 0 = 1 := by
  rw [geom_expand,Polynomial.coeff_expand hn]
  simp [geom,Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,hk]

private theorem normalized_geom_product (n k L : ℕ) (hn : 0 < n) (hk : 2 ≤ k)
    (G : P) (he : G*geom n k = 1+X^L) :
    ∃ l : ℕ, L=n*l ∧ G=Polynomial.expand (ZMod 2) n (Polynomial.contract n G) ∧
      Polynomial.contract n G * geom 1 k = 1+X^l := by
  have he' := he
  rw [geom_expand] at he'
  have hc := congrArg (Polynomial.contract n) he'
  rw [Polynomial.contract_mul_expand hn.ne'] at hc
  have hdiv : n ∣ L := by
    by_contra hnd
    have c1 : Polynomial.contract n (1+(X : P)^L) = 1 := by
      ext i
      rw [Polynomial.coeff_contract hn.ne',Polynomial.coeff_add,
        Polynomial.coeff_one,Polynomial.coeff_X_pow,Polynomial.coeff_one]
      have hne : i*n ≠ L := fun hi => hnd ⟨i,by rw [← hi,mul_comm]⟩
      simp [hne,hn.ne']
    rw [c1] at hc
    have hne : Polynomial.contract n G ≠ 0 := by
      intro hn0; rw [hn0,zero_mul] at hc; exact zero_ne_one hc
    have hd := congrArg Polynomial.natDegree hc
    rw [Polynomial.natDegree_mul hne (geom_nonzero 1 k (by decide) (by omega)),
      geom_one_degree k (by omega),Polynomial.natDegree_one] at hd
    omega
  obtain ⟨l,hl⟩ := hdiv
  have hpow : Polynomial.expand (ZMod 2) n (1+(X : P)^l) = 1+X^L := by
    simp [hl,map_pow,←pow_mul]
  rw [← hpow,Polynomial.contract_expand n hn.ne'] at hc
  refine ⟨l,hl,?_,hc⟩
  apply mul_right_cancel₀ (geom_nonzero n k hn (by omega))
  calc
    G*geom n k = 1+X^L := he
    _ = Polynomial.expand (ZMod 2) n (1+X^l) := hpow.symm
    _ = Polynomial.expand (ZMod 2) n (Polynomial.contract n G*geom 1 k) :=
      congrArg _ hc.symm
    _ = Polynomial.expand (ZMod 2) n (Polynomial.contract n G)*geom n k := by
      rw [map_mul,← geom_expand]

private theorem support_pow_sum (s : Finset ℕ) :
    (∑ i ∈ s, (X : P)^i).support = s := by
  ext i
  simp [Polynomial.mem_support_iff,Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow]

private theorem geom_support (k l : ℕ) (hk : 0 < k) :
    (geom k l).support = (Finset.range l).image (fun i => k*i) := by
  have eq : geom k l = ∑ i ∈ (Finset.range l).image (fun i => k*i), (X : P)^i := by
    unfold geom
    rw [Finset.sum_image]
    · simp [←pow_mul]
    · intro x _ y _ h
      exact (Nat.mul_left_cancel_iff hk).mp h
  rw [eq,support_pow_sum]

private theorem support_add_disjoint (p q : P) (h : Disjoint p.support q.support) :
    (p+q).support = p.support∪q.support := by
  ext i
  rw [Polynomial.mem_support_iff,Polynomial.coeff_add,Finset.mem_union]
  by_cases hp : i ∈ p.support
  · have hq : i ∉ q.support := fun hm => Finset.disjoint_left.mp h hp hm
    simp [hp,hq,Polynomial.mem_support_iff.mp hp,Polynomial.notMem_support_iff.mp hq]
  · simp [hp,Polynomial.notMem_support_iff.mp hp,Polynomial.mem_support_iff]

private theorem weight_geom_pair (k l : ℕ) (hk : 2 ≤ k) :
    weight ((1+(X : P))*geom k l)=2*l := by
  let G := geom k l
  have hdisj : Disjoint G.support (((X : P)^1)*G).support := by
    rw [support_shift]
    change Disjoint (geom k l).support ((geom k l).support.image (fun i => i+1))
    rw [geom_support k l (by omega)]
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hi
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hj
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hj
    have he : k*v+1=k*u := by omega
    have hd : k ∣ k*v+1 := he ▸ dvd_mul_right k u
    have h1 : k ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_right k v)).mpr hd
    have := Nat.dvd_one.mp h1
    omega
  have hcard : weight G=l := by
    unfold weight G
    rw [geom_support k l (by omega),Finset.card_image_of_injective,Finset.card_range]
    exact fun x y h => (Nat.mul_left_cancel_iff (show 0<k by omega)).mp h
  change weight ((1+(X : P))*G)=2*l
  rw [add_mul,one_mul,←pow_one X]
  unfold weight
  rw [support_add_disjoint _ _ hdisj,Finset.card_union_of_disjoint hdisj]
  change weight G + weight (((X : P)^1)*G) = 2*l
  rw [weight_shift,hcard]
  omega

private theorem core_classification (G : P) (k l : ℕ) (hk : 2 ≤ k)
    (hw : weight G=4) (he : G*geom 1 k=1+X^l) :
    G=(1+X)*(1+X^k) := by
  have hroot : G.eval 1=0 := by
    rw [eval_one_weight,hw]
    decide
  have hd : (1+(X : P)) ∣ G := by
    have h : (X-Polynomial.C (1 : ZMod 2)) ∣ G :=
      Polynomial.dvd_iff_isRoot.mpr hroot
    simpa [Polynomial.C_1,sub_eq_add_neg,neg_one_eq_one,add_comm] using h
  obtain ⟨H,hH⟩ := hd
  have hb : (1+(X : P)^k)*H=1+X^l := by
    calc
      _ = ((1+(X : P))*geom 1 k)*H := by
        rw [show (1+(X : P))*geom 1 k=1+X^k by simpa using geom_identity 1 k]
      _ = G*geom 1 k := by rw [hH]; ac_rfl
      _ = _ := he
  obtain ⟨j,hj⟩ := (binomial_dvd_iff k l (by omega)).mp ⟨H,hb.symm⟩
  have Hform : H=geom k j := by
    apply mul_left_cancel₀ (binomial_ne_zero k (by omega))
    rw [hb,geom_identity,hj]
  rw [hH,Hform,weight_geom_pair k j hk] at hw
  have hj2 : j=2 := by omega
  rw [hH,Hform,hj2]
  simp [geom,Finset.sum_range_succ]

theorem binomial_tetranomial_bad_iff (n : ℕ) (hn : 0<n) (g : P) (hgw : weight g=4) :
    (∃ p : P, p ≠ 0 ∧ weight ((1+X^n)*p)+weight (g*p) < 6) ↔
    ∃ e k : ℕ, 2≤k ∧ g=X^e*((1+X^n)*(1+X^(n*k))) := by
  constructor
  · rintro ⟨p,hp,hbad⟩
    have hg : g ≠ 0 := by
      intro h; rw [h] at hgw; simp [weight] at hgw
    have hfe : (1+(X : P)^n).eval 1=0 := by
      have h := poly_add_self (1:P)
      have he := congrArg (Polynomial.eval (1:ZMod 2)) h
      simpa using he
    have hge : g.eval 1=0 := by rw [eval_one_weight,hgw]; decide
    have h1 := weight_two_or_more ((1+X^n)*p)
      (mul_ne_zero (binomial_ne_zero n hn) hp) (by simp [hfe])
    have h2 := weight_two_or_more (g*p) (mul_ne_zero hg hp) (by simp [hge])
    obtain ⟨u,hu⟩ := even_weight_of_eval_zero ((1+X^n)*p) (by simp [hfe])
    obtain ⟨v,hv⟩ := even_weight_of_eval_zero (g*p) (by simp [hge])
    have wf : weight ((1+X^n)*p)=2 := by omega
    have wg : weight (g*p)=2 := by omega
    obtain ⟨a,k,hkp,hpgeom⟩ := geometric_quotient n hn p hp wf
    obtain ⟨e,G,hG,hG0⟩ := normalize g hg
    have hGw : weight G=4 := by rwa [hG,weight_shift] at hgw
    have hGprod : weight (G*geom n k)=2 := by
      have eq : g*p=X^(e+a)*(G*geom n k) := by rw [hG,hpgeom,pow_add]; ac_rfl
      rwa [eq,weight_shift] at wg
    have hk : 2≤k := by
      by_contra h
      have he : k=1 := by omega
      rw [he] at hGprod
      simp [geom,hGw] at hGprod
    have coeff0 : (G*geom n k).coeff 0=1 := by
      rw [Polynomial.mul_coeff_zero,hG0,geom_coeff_zero n k hn hkp,mul_one]
    obtain ⟨b,L,hbL,hEq⟩ := exists_binomial_of_weight_two (G*geom n k) hGprod
    have hb0 : b=0 := by
      by_contra h
      have hL : L ≠ 0 := by omega
      rw [hEq,Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_X_pow] at coeff0
      simp [Ne.symm h,Ne.symm hL] at coeff0
    rw [hb0,pow_zero] at hEq
    obtain ⟨l,_,hGexp,hcore⟩ := normalized_geom_product n k L hn hk G hEq
    have hcorew : weight (Polynomial.contract n G)=4 := by
      rwa [hGexp,weight_expand n hn] at hGw
    have hcf := core_classification (Polynomial.contract n G) k l hk hcorew hcore
    refine ⟨e,k,hk,?_⟩
    rw [hG,hGexp,hcf]
    simp [map_mul,map_pow,←pow_mul]
  · rintro ⟨e,k,hk,rfl⟩
    obtain ⟨p,hp,hf,hg⟩ := exceptional_witness n k e hn hk
    exact ⟨p,hp,by omega⟩

theorem binomial_tetranomial_good_iff (n : ℕ) (hn : 0<n) (g : P) (hgw : weight g=4) :
    (∀ p : P, p ≠ 0 → 6 ≤ weight ((1+X^n)*p)+weight (g*p)) ↔
    ¬ ∃ e k : ℕ, 2≤k ∧ g=X^e*((1+X^n)*(1+X^(n*k))) := by
  rw [←binomial_tetranomial_bad_iff n hn g hgw]
  constructor
  · rintro h ⟨p,hp,hbad⟩
    exact (not_lt_of_ge (h p hp)) hbad
  · intro h p hp
    exact Nat.le_of_not_gt (fun hh => h ⟨p,hp,hh⟩)

theorem shifted_binomial_tetranomial_good_iff (a n : ℕ) (hn : 0<n) (g : P) (hgw : weight g=4) :
    (∀ p : P, p ≠ 0 → 6 ≤ weight ((X^a*(1+X^n))*p)+weight (g*p)) ↔
    ¬ ∃ e k : ℕ, 2≤k ∧ g=X^e*((1+X^n)*(1+X^(n*k))) := by
  simp only [mul_assoc,weight_shift]
  exact binomial_tetranomial_good_iff n hn g hgw

end BinaryWeight
