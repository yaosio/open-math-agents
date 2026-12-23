import TripleCarry
import Mathlib.Data.Nat.GCD.BigOperators

namespace RankCarry
open Phase19 CrossCarry ChargeArithmetic
open scoped BigOperators Function

abbrev BaseProd (P : Finset ℕ) : ℕ := ∏ p ∈ P, p
def PowProd (P : Finset ℕ) (a : ℕ → ℕ) : ℕ := ∏ p ∈ P, p^(a p)
def PrimeSet (P : Finset ℕ) : Prop := ∀ p ∈ P, p.Prime

theorem pow_prod_add {P : Finset ℕ} (a b : ℕ → ℕ) :
    PowProd P (fun x => a x+b x)=PowProd P a*PowProd P b := by
  unfold PowProd
  simp only [pow_add,Finset.prod_mul_distrib]

theorem pow_prod_pos {P : Finset ℕ} (hP : PrimeSet P) (a : ℕ → ℕ) :
    0<PowProd P a := by
  exact Finset.prod_pos (fun x hx => pow_pos (hP x hx).pos _)

theorem coprime_pow_prod_right {P : Finset ℕ} {N : ℕ} (h : N.Coprime (BaseProd P))
    (a : ℕ → ℕ) : N.Coprime (PowProd P a) :=
  Nat.Coprime.prod_right (fun p hp => ((Nat.coprime_prod_right_iff.mp h) p hp).pow_right _)

theorem sigma_product {P : Finset ℕ} (hP : PrimeSet P) (a : ℕ → ℕ) :
    sig (PowProd P a) = ∏ p ∈ P, G p (a p+1) := by
  unfold PowProd
  rw [ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
  · apply Finset.prod_congr rfl
    intro p hp
    exact gpow (hP p hp) _
  · intro p hp q hq hne
    exact (((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hne).pow_left _).pow_right _

theorem extract_prime_set {P : Finset ℕ} {F : ℕ} (hP : PrimeSet P) (hF : F≠0) :
    ∃ K : ℕ, F=PowProd P (fun p => F.factorization p)*K ∧ K.Coprime (BaseProd P) := by
  induction P using Finset.induction_on generalizing F with
  | empty => exact ⟨F,by simp [PowProd],by simp⟩
  | @insert p R hpR ih =>
    have hp := hP p (Finset.mem_insert_self p R)
    obtain ⟨X,hX,hXp⟩ := exact_factor hp hF
    have hX0 : X≠0 := by intro h; simp [h] at hX; exact hF hX
    have hPR : PrimeSet R := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨K,hK,hKR⟩ := ih hPR hX0
    have hv : PowProd R (fun q => X.factorization q)=PowProd R (fun q => F.factorization q) := by
      unfold PowProd
      apply Finset.prod_congr rfl
      intro q hq
      have hc := (Nat.coprime_primes (hPR q hq) hp).mpr (fun h => hpR (h ▸ hq))
      have hFv : F.factorization q=X.factorization q := by
        rw [hX]
        exact TripleCarry.factorization_mul_coprime_left (hPR q hq) (hc.pow_right _)
          (pow_ne_zero _ (Nat.ne_of_gt hp.pos)) hX0
      change q^(X.factorization q)=q^(F.factorization q)
      rw [hFv]
    have hKp : p.Coprime K := hp.coprime_iff_not_dvd.mpr
      (fun h => hXp (hK ▸ dvd_mul_of_dvd_right h _))
    refine ⟨K,?_,?_⟩
    · unfold PowProd at *
      rw [Finset.prod_insert hpR]
      calc
        F = p^(F.factorization p)*X := hX
        _ = _ := by rw [hK,hv,mul_assoc]
    · change K.Coprime (∏ q ∈ insert p R, q)
      rw [Finset.prod_insert hpR]
      exact hKp.symm.mul_right hKR

def QuietAt (P : Finset ℕ) (p L : ℕ) : Prop := (G p L).Coprime (BaseProd P)

theorem quiet_of_no_other {P : Finset ℕ} {p L : ℕ} (hP : PrimeSet P)
    (hL : 0<L) (h : ∀ q∈P, q≠p → ¬q∣G p L) :
    QuietAt P p L := by
  apply Nat.Coprime.prod_right
  intro q hq
  apply Nat.Coprime.symm
  apply (hP q hq).coprime_iff_not_dvd.mpr
  by_cases he : q=p
  · subst q
    exact own_not_dvd (hP p hq).one_lt hL
  · exact h q hq he

structure Payment (P : Finset ℕ) (s A : ℕ) (t : ℕ → ℕ) where
  H : ℕ
  D : ℕ
  U : ℕ
  hH : 0<H
  hHc : H.Coprime (BaseProd P)
  hDc : D.Coprime (BaseProd P)
  hUc : U.Coprime (BaseProd P)
  hD : D∣G s A
  hRatio : sig H*D=PowProd (P.erase s) t*U*H

/-- Arbitrary rank: keep one source row and jointly choose the lengths
of all the other rows, using one fully paid auxiliary block. -/
theorem anchored {P : Finset ℕ} {s : ℕ} {a t : ℕ → ℕ}
    (hP : PrimeSet P) (hs : s∈P) (H : Payment P s (a s+1) t)
    (hQuiet : ∀ q ∈ P.erase s, QuietAt P q
      (a q+(G s (a s+1)).factorization q+t q+1)) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=PowProd P a := by
  classical
  let R := P.erase s
  let F := G s (a s+1)
  let v := fun q => F.factorization q
  let B := fun q => a q+v q+t q
  let m := s^(a s)*PowProd R B*H.H
  let T := PowProd P a
  have hPR : PrimeSet R := fun q hq => hP q (Finset.mem_of_mem_erase hq)
  have hps := hP s hs
  obtain ⟨X,hX⟩ := H.hD
  have hF0 : F≠0 := Nat.ne_of_gt (Gpos _ _ (by omega))
  have hFD : F=H.D*X := hX
  have hD0 : H.D≠0 := by intro h; simp [h] at hFD; exact hF0 hFD
  have hX0 : X≠0 := by intro h; simp [h] at hFD; exact hF0 hFD
  obtain ⟨K,hK,hKR⟩ := extract_prime_set hPR hX0
  have hv : PowProd R (fun q => X.factorization q)=PowProd R v := by
    unfold PowProd
    apply Finset.prod_congr rfl
    intro q hq
    have hDq := ((Nat.coprime_prod_right_iff.mp H.hDc) q (Finset.mem_of_mem_erase hq)).symm
    have h' : v q=X.factorization q := by
      unfold v; rw [hFD]
      exact TripleCarry.factorization_mul_coprime_left (hPR q hq) hDq hD0 hX0
    rw [h']
  have hF : F=H.D*PowProd R v*K := by rw [hFD,hK,hv]; ring
  have hKs : ¬s∣K := by
    intro h
    have hd : s∣F := by rw [hF]; exact dvd_mul_of_dvd_right h _
    exact own_not_dvd hps.one_lt (show 0<a s+1 by omega) hd
  have hPI : insert s R=P := Finset.insert_erase hs
  have hsR : s∉R := Finset.notMem_erase s P
  have hBases : BaseProd P=s*BaseProd R := by
    change (∏ q ∈ P, q)=s*∏ q ∈ R,q
    rw [←hPI,Finset.prod_insert hsR]
  have hKc : K.Coprime (BaseProd P) := by
    rw [hBases]
    exact (hps.coprime_iff_not_dvd.mpr hKs).symm.mul_right hKR
  have hm : 0<m := Nat.mul_pos (Nat.mul_pos (pow_pos hps.pos _) (pow_prod_pos hPR B)) H.hH
  have hT : 0<T := pow_prod_pos hP a
  have hT' : T=s^(a s)*PowProd R a := by
    unfold T PowProd
    rw [←hPI,Finset.prod_insert hsR]
  have h₁ : (s^(a s)).Coprime (PowProd R B) := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hne : s≠q := (Finset.ne_of_mem_erase hq).symm
    exact (((Nat.coprime_primes hps (hPR q hq)).mpr hne).pow_left _).pow_right _
  have h₂ : (s^(a s)*PowProd R B).Coprime H.H := by
    have hg q (hq : q∈P) : q.Coprime H.H := ((Nat.coprime_prod_right_iff.mp H.hHc) q hq).symm
    exact ((hg s hs).pow_left _).mul_left
      (Nat.Coprime.prod_left fun q hq => (hg q (Finset.mem_of_mem_erase hq)).pow_left _)
  let W := ∏ q ∈ R, G q (B q+1)
  have hSigma : sig m=F*W*sig H.H := by
    unfold m F W; rw [sigmul h₂,sigmul h₁,gpow hps,sigma_product hPR]
  let N := K*W*H.U
  have hN : N.Coprime (BaseProd P) :=
    (hKc.mul_left (Nat.Coprime.prod_left hQuiet)).mul_left H.hUc
  have hn : T.Coprime N := (coprime_pow_prod_right hN a).symm
  have hB : PowProd R B=PowProd R a*PowProd R v*PowProd R t := by
    unfold B
    rw [pow_prod_add,pow_prod_add]
  have hEq : sig m*T=N*m := by
    rw [hSigma,hF,hT']
    unfold N m; rw [hB]
    calc
      _ = (sig H.H*H.D)*(PowProd R v*K*W*(s^(a s)*PowProd R a)) := by ring
      _ = _ := by rw [H.hRatio]; ring
  have hr : ((sig m:ℚ)/(m:ℚ))=(N:ℚ)/(T:ℚ) := by
    exact (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT))).mpr (by exact_mod_cast hEq)
  exact ⟨m,hm,by rw [hr,den_of_coprime hT hn]⟩

#print axioms extract_prime_set
#print axioms anchored
end RankCarry
