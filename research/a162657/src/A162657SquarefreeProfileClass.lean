import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Prime.Factorial
namespace A162657SquarefreeProfileClass
open Finset ArithmeticFunction
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def G (q L : ℕ) : ℕ := ∑ i∈range L,q^i

abbrev v (p n : ℕ) : ℕ := n.factorization p

theorem G_sub_one (x n : ℕ) (hx : 1≤x) : (x-1)*G x n=x^n-1 := by
  have h : (x-1)+1=x := by omega
  have hh := geom_sum_mul_add (x-1) n
  rw [h] at hh
  change G x n*(x-1)+1=x^n at hh
  rw [mul_comm (x-1),←hh,Nat.add_sub_cancel]


def PowProd (P : Finset ℕ) (a : ℕ → ℕ) : ℕ := ∏ p ∈ P, p^(a p)

def PrimeSet (P : Finset ℕ) : Prop := ∀ p ∈ P, p.Prime

theorem pow_prod_pos {P : Finset ℕ} (hP : PrimeSet P) (a : ℕ → ℕ) :
    0<PowProd P a := by
  exact Finset.prod_pos (fun x hx => pow_pos (hP x hx).pos _)


theorem coprime_modEq {a b N : ℕ} (h : a ≡ b [MOD N]) (hb : b.Coprime N) :
    a.Coprime N := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpn
  have hh := h.of_dvd hpn
  have hpb : p∣b := Nat.modEq_zero_iff_dvd.mp
    (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpa))
  have hC := (hb.coprime_dvd_left hpb).coprime_dvd_right hpn
  exact hp.not_dvd_one (by simpa using hC)

theorem coprime_predecessor (n : ℕ) (hn : 0<n) : (n-1).Coprime n := by
  apply Nat.coprime_of_dvd
  intro p hp h₁ h₂
  have h := Nat.dvd_sub h₂ h₁
  have h1 : n-(n-1)=1 := by omega
  exact hp.not_dvd_one (h1 ▸ h)

theorem exists_gate_residue {R t : ℕ} (hR : R.Prime) (ht : 1<t) (hDiv : t∣R-1) :
    ∃ a : ℕ, a.Coprime R ∧ ∀ q : ℕ, 1≤q → q ≡ a [MOD R] → R∣G q t := by
  classical
  let _ : Fact R.Prime := ⟨hR⟩
  have ht' : t∣Fintype.card (ZMod R)ˣ := (ZMod.card_units R).symm ▸ hDiv
  let T : Finset (ZMod R)ˣ := Finset.univ.filter (fun u => orderOf u=t)
  have hT : T.card=t.totient := IsCyclic.card_orderOf_eq_totient ht'
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (hT.symm ▸ Nat.totient_pos.mpr (by omega : 0<t))
  have hOrd : orderOf u=t := (Finset.mem_filter.mp hu).2
  let x : ZMod R := u
  let a : ℕ := x.val
  have ha : (a:ZMod R)=x := ZMod.natCast_zmod_val x
  have hNe0 : x≠0 := u.ne_zero
  have hNe1 : x≠1 := by
    intro h
    have hh : u=1 := Units.ext h
    rw [hh,orderOf_one] at hOrd
    omega
  have hPow : x^t=1 := by
    have h := pow_orderOf_eq_one u
    rw [hOrd] at h
    exact congrArg (fun v : (ZMod R)ˣ => (v:ZMod R)) h
  have hA : a.Coprime R := (hR.coprime_iff_not_dvd.mpr (fun h =>
    hNe0 (ha ▸ (ZMod.natCast_eq_zero_iff a R).mpr h))).symm
  refine ⟨a,hA,?_⟩
  intro q hq hqA
  have hx : (q:ZMod R)=x := ((ZMod.natCast_eq_natCast_iff q a R).mpr hqA).trans ha
  have htq : 0<q^t := pow_pos (by omega) _
  have hNum : (q-1)*G q t+1 = q^t := by
    rw [G_sub_one _ _ hq]
    omega
  have hZ := congrArg (fun n : ℕ => (n:ZMod R)) hNum
  push_cast [Nat.cast_sub hq] at hZ
  rw [hx,hPow,add_eq_right] at hZ
  have hsub : x-1≠0 := sub_ne_zero.mpr hNe1
  exact (ZMod.natCast_eq_zero_iff (G q t) R).mp ((mul_eq_zero.mp hZ).resolve_left hsub)

theorem crt_charge_residue {P : Finset ℕ} (hP : PrimeSet P) (c : ℕ→ℕ)
    (hc : ∀ p∈P, 0<c p) :
    ∃ x : ℕ, x.Coprime (PowProd P (fun p=>c p+1)) ∧
      ∀ p∈P, x ≡ p^(c p)-1 [MOD p^(c p+1)] := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨1,by simp [PowProd],by simp⟩
  | @insert p S hpS ih =>
    have hp := hP p (mem_insert_self _ _)
    have hPS : PrimeSet S := fun q hq=>hP q (mem_insert_of_mem hq)
    obtain ⟨x,hx,hX⟩ := ih hPS (fun q hq=>hc q (mem_insert_of_mem hq))
    let D := PowProd S (fun p=>c p+1)
    have hD : p.Coprime D := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact ((Nat.coprime_primes hp (hPS q hq)).mpr (fun he=>hpS (he ▸ hq))).pow_right _
    let y := Nat.chineseRemainder (hD.pow_left (c p+1)) (p^(c p)-1) x
    have hYp : (p^(c p)-1).Coprime (p^(c p+1)) :=
      ((coprime_predecessor (p^(c p)) (pow_pos hp.pos _)).coprime_dvd_right
        (by simpa using pow_dvd_pow p (show 1≤c p by have := hc p (mem_insert_self _ _); omega))).pow_right _
    have hY := (coprime_modEq y.prop.1 hYp).mul_right (coprime_modEq y.prop.2 hx)
    refine ⟨y.val,?_,?_⟩
    · simpa [D,PowProd,prod_insert hpS] using hY
    · intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact y.prop.1
      · exact (y.prop.2.of_dvd (dvd_prod_of_mem _ hq)).trans (hX q hq)

theorem token_weight_from_mod {p r w : ℕ} (hp : p.Prime) (_hw : 0<w)
    (h : r ≡ p^w-1 [MOD p^(w+1)]) :
    v p (r+1)=w := by
  have hPot : 0<p^w := pow_pos hp.pos _
  have hC := h.add (Nat.ModEq.refl 1)
  rw [show p^w-1+1=p^w by omega] at hC
  have h₁ : p^w∣r+1 := Nat.modEq_zero_iff_dvd.mp
    ((hC.of_dvd (pow_dvd_pow _ (Nat.le_succ _))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have h₂ : ¬p^(w+1)∣r+1 := by
    intro hd
    have he : p^(w+1)∣p^w := Nat.modEq_zero_iff_dvd.mp
      (hC.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    exact (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _)))
      (Nat.le_of_dvd hPot he)
  have ha : w≤v p (r+1) := (hp.pow_dvd_iff_le_factorization (by omega)).mp h₁
  have hb : ¬w+1≤v p (r+1) :=
    fun hl=>h₂ ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hl)
  omega

/-- One unit progression produces all prescribed positive valuations
and an arbitrary specified prime return order d outside their support. -/
theorem profile_outside {S : Finset ℕ} (hS : PrimeSet S) {d : ℕ}
    (hd : d.Prime) (hdS : d∉S) (j : ℕ→ℕ) (hj : ∀ p∈S,0<j p) :
    ∃ M a : ℕ,0<M ∧ a.Coprime M ∧
      ∀ r : ℕ,0<r → (r ≡ a [MOD M]) → d∣r-1 ∧ ∀ p∈S,v p (r+1)=j p := by
  let N:=PowProd S (fun p=>j p+1)
  have hN : 0<N := pow_prod_pos hS _
  obtain ⟨x,hx,hX⟩:=crt_charge_residue hS j hj
  have hDN : d.Coprime N := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((Nat.coprime_primes hd (hS p hp)).mpr (fun he=>hdS (he ▸ hp))).pow_right _
  let y:=Nat.chineseRemainder hDN 1 x
  have hy : y.val.Coprime (d*N) := (coprime_modEq y.prop.1 (Nat.coprime_one_left _)).mul_right
    (coprime_modEq y.prop.2 hx)
  refine ⟨d*N,y.val,Nat.mul_pos hd.pos hN,hy,?_⟩
  intro r hr hR
  have hRd := (hR.of_dvd (dvd_mul_right d N)).trans y.prop.1
  have hRN := (hR.of_dvd (dvd_mul_left N d)).trans y.prop.2
  refine ⟨(Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.sub (by omega) (le_refl 1) hRd (Nat.ModEq.refl 1))),?_⟩
  intro p hp
  exact token_weight_from_mod (hS p hp) (hj p hp) ((hRN.of_dvd (dvd_prod_of_mem _ hp)).trans (hX p hp))

/-- When d=2 belongs to S, the same positive profile automatically
provides odd squarefree coupons, so no incompatible CRT condition arises. -/
theorem profile_two {S : Finset ℕ} (hS : PrimeSet S) (h2 : 2∈S)
    (j : ℕ→ℕ) (hj : ∀ p∈S,0<j p) :
    ∃ M a : ℕ,0<M ∧ a.Coprime M ∧
      ∀ r : ℕ,0<r → (r ≡ a [MOD M]) → 2∣r-1 ∧ ∀ p∈S,v p (r+1)=j p := by
  let N:=PowProd S (fun p=>j p+1)
  obtain ⟨x,hx,hX⟩:=crt_charge_residue hS j hj
  refine ⟨N,x,pow_prod_pos hS _,hx,?_⟩
  intro r hr hR
  have hv (p : ℕ) (hp : p∈S) : v p (r+1)=j p :=
    token_weight_from_mod (hS p hp) (hj p hp) ((hR.of_dvd (dvd_prod_of_mem _ hp)).trans (hX p hp))
  have hdiv : 2∣r+1 := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : r+1≠0)).mpr (by
    change 1≤v 2 (r+1)
    rw [hv 2 h2]
    exact hj 2 h2)
  exact ⟨by omega,hv⟩

/-- An odd fixed return prime in the receiver support necessarily has
zero charge for a squarefree coupon of that return. All other positive
charges can still be prescribed in one unit progression. -/
theorem profile_neutral {S : Finset ℕ} (hS : PrimeSet S) {d : ℕ} (hd : d.Prime)
    (hd2 : d≠2) (_hdS : d∈S) (j : ℕ→ℕ) (hjD : j d=0)
    (hj : ∀ p∈S.erase d,0<j p) :
    ∃ M a : ℕ,0<M ∧ a.Coprime M ∧
      ∀ r : ℕ,0<r → (r ≡ a [MOD M]) → d∣r-1 ∧ ∀ p∈S,v p (r+1)=j p := by
  classical
  obtain ⟨M,a,hM,ha,hGood⟩:=profile_outside (fun p hp=>hS p (mem_of_mem_erase hp)) hd
    (notMem_erase d S) j hj
  refine ⟨M,a,hM,ha,?_⟩
  intro r hr hR
  obtain ⟨hD,hV⟩:=hGood r hr hR
  refine ⟨hD,?_⟩
  intro p hp
  by_cases he:p=d
  · subst p
    rw [hjD]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have h2 := Nat.dvd_sub h hD
    have he : r+1-(r-1)=2 := by omega
    rw [he] at h2
    exact hd2 ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h2)
  · exact hV p (mem_erase.mpr ⟨he,hp⟩)

/-- Exact squarefree credit-profile progression for each compatible
fixed prime length gate. -/
theorem coupon_profile_class {S : Finset ℕ} (hS : PrimeSet S) {d : ℕ} (hd : d.Prime)
    (j : ℕ→ℕ)
    (hj : ∀ p∈S, if p=d ∧ d≠2 then j p=0 else 0<j p) :
    ∃ M a : ℕ,0<M ∧ a.Coprime M ∧
      ∀ r : ℕ,0<r → (r ≡ a [MOD M]) → d∣r-1 ∧ ∀ p∈S,v p (r+1)=j p := by
  classical
  by_cases hds : d∈S
  · by_cases h2 : d=2
    · subst d
      exact profile_two hS hds j (by simpa using hj)
    · exact profile_neutral hS hd h2 hds j (by simpa [h2] using hj d hds)
        (fun p hp=>by simpa [ne_of_mem_erase hp] using hj p (mem_of_mem_erase hp))
  · exact profile_outside hS hd hds j (fun p hp=>by
      have hpD : p≠d := fun h=>hds (h ▸ hp)
      simpa [hpD] using hj p hp)

/-- Arbitrarily large squarefree coupons of a fixed compatible profile
can be chosen together with a nontrivial prime residue class funding
that coupon on the prescribed length gate. -/
theorem arbitrarily_large_profile_coupon {S : Finset ℕ} (hS : PrimeSet S) {d : ℕ}
    (hd : d.Prime) (j : ℕ→ℕ)
    (hj : ∀ p∈S, if p=d ∧ d≠2 then j p=0 else 0<j p) (B : ℕ) :
    ∃ r>B,r.Prime ∧ (∀ p∈S,p<r) ∧ (∀ p∈S,v p (r+1)=j p) ∧
      ∃ a : ℕ,a.Coprime r ∧ ∀ q : ℕ,1≤q → (q ≡ a [MOD r]) → r∣G q d := by
  obtain ⟨M,x,hM,hx,hGood⟩:=coupon_profile_class hS hd j hj
  obtain ⟨r,hrB,hr,hR⟩:=Nat.forall_exists_prime_gt_and_modEq (B+S.sup id+d) hM.ne' hx
  obtain ⟨hDiv,hVals⟩:=hGood r hr.pos hR
  refine ⟨r,by omega,hr,?_,hVals,exists_gate_residue hr hd.one_lt hDiv⟩
  intro p hp
  have hle : p≤S.sup id := le_sup (f:=id) hp
  omega

#print axioms coupon_profile_class
#print axioms arbitrarily_large_profile_coupon
end A162657SquarefreeProfileClass
