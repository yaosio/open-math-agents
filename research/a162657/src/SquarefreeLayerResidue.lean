import CompositeNeutralReserve
namespace SquarefreeLayerResidue
open Finset Polynomial ArithmeticFunction
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open scoped BigOperators ArithmeticFunction.Moebius
set_option maxHeartbeats 8000000

/-- At a squarefree index d>1, the squared cyclotomic value does not
equal 1 modulo p², for any odd p>2. Möbius inversion takes place in
the group of modular units, avoiding rational-function substitution. -/
theorem square_ne_one {p d:ℕ} (hp:2<p) (hd:1<d) (hs:Squarefree d):
    ((cyclotomic d (ZMod (p^2))).eval (p:ZMod (p^2)))^2 ≠ 1:=by
  let A:=ZMod (p^2)
  let x:A:=p
  have hx:x^2=0:=by
    have h:((p^2:ℕ):ZMod (p^2))=0:=(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    change (p:ZMod (p^2))^2=0
    rw [←Nat.cast_pow]
    exact h
  have hpow (n:ℕ)(hn:2≤n):x^n=0:=by
    rw [show n=2+(n-2) by omega,pow_add,hx,zero_mul]
  let C:=fun n:ℕ=>(cyclotomic n A).eval x
  have hprod (n:ℕ)(hn:0<n):∏i∈n.divisors,C i=x^n-1:=by
    have h:=congrArg (fun P:A[X]=>P.eval x) (prod_cyclotomic_eq_X_pow_sub_one hn A)
    simpa only [C,eval_prod,eval_sub,eval_pow,eval_X,eval_one] using h
  have hU (n:ℕ)(hn:0<n):IsUnit (C n):=by
    apply isUnit_of_dvd_unit (y:=x^n-1)
    · rw [←hprod n hn]
      exact Finset.dvd_prod_of_mem C (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩)
    · by_cases h:n=1
      · subst n
        rw [pow_one]
        apply isUnit_iff_exists_inv.mpr
        refine ⟨-x-1,?_⟩
        linear_combination -hx
      · rw [hpow n (by omega),zero_sub]
        exact isUnit_one.neg
  let U:=fun n:ℕ=>if hn:0<n then (hU n hn).unit^2 else (1:Aˣ)
  let V:=fun n:ℕ=>if n=1 then U 1 else 1
  have hVal (n:ℕ)(hn:0<n):((U n:Aˣ):A)=(C n)^2:=by
    unfold U
    rw [dif_pos hn]
    simp
  have hEq (n:ℕ)(hn:0<n):∏i∈n.divisors,U i=V n:=by
    by_cases h:n=1
    · subst n
      simp [V]
    · unfold V
      rw [if_neg h]
      apply Units.ext
      change (Units.coeHom A) (∏i∈n.divisors,U i)=1
      rw [map_prod (Units.coeHom A)]
      change (∏i∈n.divisors,((U i:Aˣ):A))=1
      have hE: ∏i∈n.divisors, ↑(U i)=∏i∈n.divisors,(C i)^2:=by
        exact Finset.prod_congr rfl (fun i hi=>hVal i (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hi).1 hn))
      rw [hE,Finset.prod_pow,hprod n hn,hpow n (by omega)]
      norm_num
  have hInv:= (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq (f:=U) (g:=V)).mp hEq d (by omega)
  have hterm:∏ y∈d.divisorsAntidiagonal,V y.2 ^ μ y.1=U 1 ^ μ d:=by
    rw [Finset.prod_eq_single (d,1)]
    · simp [V]
    · intro y hy hne
      have hY: y.2≠1:=by
        intro h
        have he: y.1=d:=by have hh:=(Nat.mem_divisorsAntidiagonal.mp hy).1;rw [h,mul_one] at hh;exact hh
        exact hne (Prod.ext he h)
      simp [V,hY]
    · intro h
      exfalso
      exact h (Nat.mem_divisorsAntidiagonal.mpr ⟨by simp,by omega⟩)
  have hU1:U 1≠1:=by
    intro hu
    have hV:=hVal 1 (by decide)
    rw [hu,Units.val_one] at hV
    have hC1:C 1=x-1:=by simp [C]
    rw [hC1] at hV
    have hz:(2:A)*x=0:=by linear_combination hx+hV
    have hz':((2*p:ℕ):ZMod (p^2))=0:=by push_cast;exact hz
    have hD: p^2∣2*p:=(ZMod.natCast_eq_zero_iff _ _).mp hz'
    have h2:p∣2:=Nat.dvd_of_mul_dvd_mul_right (by omega :0<p) (by simpa [pow_two,mul_comm] using hD)
    exact (Nat.not_dvd_of_pos_of_lt (by decide :0<2) hp) h2
  rw [hterm] at hInv
  intro h
  have hdU:U d=1:=Units.ext (by rw [hVal d (by omega),show C d^2=1 from h,Units.val_one])
  rw [hdU] at hInv
  have hm:=ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
  have hm':μ d=1∨μ d=-1:=by
    by_cases hn:0≤μ d
    · left; rwa [abs_of_nonneg hn] at hm
    · right; rw [abs_of_neg (by omega)] at hm; omega
  rcases hm' with hm'|hm'
  · exact hU1 (by simpa [hm'] using hInv)
  · exact hU1 (by simpa [hm',inv_eq_one] using hInv)
/-- Every squarefree cyclotomic index provides a low p-credit root,
without requiring its primitive prime to have low credit. -/
theorem low_root {p d:ℕ} (hp:p.Prime) (hp3:3≤p) (hd:1<d) (hs:Squarefree d):
    ∃r:ℕ,r.Prime∧r∣((cyclotomic d ℤ).eval (p:ℤ)).natAbs∧v p (r+1)≤1:=by
  classical
  let Z:ℤ:=(cyclotomic d ℤ).eval (p:ℤ)
  let F:=Z.natAbs
  have hF:0<F:=by
    have h:=sub_one_pow_totient_lt_natAbs_cyclotomic_eval hd (by omega :p≠1)
    change (p-1)^d.totient<F at h
    omega
  by_contra! h
  have hBad:∀r∈F.primeFactors,(r:ZMod (p^2))=-1:=by
    intro r hr
    have hd:=Nat.mem_primeFactors.mp hr
    have hV:=h r hd.1 hd.2.1
    have hD:=(hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr (show 2≤v p (r+1) by omega)
    have hZ:=(ZMod.natCast_eq_zero_iff (r+1) (p^2)).mpr hD
    push_cast at hZ
    exact eq_neg_of_add_eq_zero_left hZ
  have hSquare:(F:ZMod (p^2))^2=1:=by
    have hFac:=Nat.prod_primeFactors_pow_factorization hF.ne'
    conv_lhs => rw [hFac]
    push_cast
    rw [←Finset.prod_pow]
    apply Finset.prod_eq_one
    intro r hr
    rw [hBad r hr,←pow_mul,mul_comm,pow_mul]
    norm_num
  have hAbs:(F:ℤ)^2=Z^2:=by
    unfold F
    rw [←Int.natCast_pow,←Int.natAbs_pow,Int.natAbs_of_nonneg (sq_nonneg Z)]
  have hZcast: (cyclotomic d (ZMod (p^2))).eval (p:ZMod (p^2))=(Z:ZMod (p^2)):=by
    simpa [Z] using (cyclotomic.eval_apply (p:ℤ) d (Int.castRingHom (ZMod (p^2))))
  have hh:=congrArg (Int.castRingHom (ZMod (p^2))) hAbs
  have hh':(F:ZMod (p^2))^2=(Z:ZMod (p^2))^2:=by simpa using hh
  exact (square_ne_one (p:=p) (d:=d) (by omega) hd hs) (by rw [hZcast,←hh',hSquare])

/-- The absolute evaluated cyclotomic factor divides the source geometric
sum, because (X−1)Φ_d(X) divides X^d−1. -/
theorem cyclo_funds {p d L:ℕ} (hp:1<p) (hd:1<d) (hDL:d∣L):
    ((cyclotomic d ℤ).eval (p:ℤ)).natAbs∣G p L:=by
  have hpoly:=X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨one_dvd d,hd⟩)
  have heval:=map_dvd (evalRingHom (p:ℤ)) hpoly
  change ((X^1-1)*cyclotomic d ℤ).eval (p:ℤ)∣(X^d-1:ℤ[X]).eval (p:ℤ) at heval
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,pow_one] at heval
  have hnat:=Int.natAbs_dvd_natAbs.mpr heval
  have habs (i:ℕ):((p:ℤ)^i-1).natAbs=p^i-1:=by
    rw [←Int.natCast_pow,←Int.natCast_one,←Int.natCast_sub (one_le_pow₀ hp.le),Int.natAbs_natCast]
  rw [Int.natAbs_mul,show ((p:ℤ)-1).natAbs=p-1 by simpa using habs 1,habs d,←G_sub_one p d hp.le] at hnat
  have hD:=Nat.dvd_of_mul_dvd_mul_left (by omega :0<p-1) hnat
  obtain ⟨k,hk⟩:=hDL
  rw [hk]
  exact hD.trans (period_funding (dvd_refl _))

#print axioms low_root
#print axioms cyclo_funds
#print axioms square_ne_one
end SquarefreeLayerResidue
