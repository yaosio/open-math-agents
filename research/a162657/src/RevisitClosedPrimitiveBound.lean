import RevisitDyadicMarker
namespace RevisitClosedPrimitiveBound
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 12000000

/-- A sigma-closed reachable state must contain all prime
divisors of every current geometric row. If a primitive
prime of order L exists, then a used prime exceeds L.
This is independent of the cleared target and does not
require any maximality hypothesis. -/
theorem primitive_used {n M W u L R r:ℕ}
    (hn:0<n) (h:Reach n M W)
    (hu:u.Prime) (hr:r.Prime) (hL:1<L) (hOrd:orderOf (u:ZMod r)=L)
    (hC:u.Coprime R) (hm:M=u^(L-1)*R)
    (hClosed:∀s:ℕ,s.Prime → s∣W → s∣M):
    L<r∧r∣M:=by
  let _ : Fact r.Prime:=⟨hr⟩
  have hNz:(u:ZMod r)≠0:=by intro hz;rw [hz,orderOf_zero] at hOrd;omega
  have hOD:=ZMod.orderOf_dvd_card_sub_one hNz
  rw [hOrd] at hOD
  have hLt:L<r:=by have hh:=Nat.le_of_dvd (show 0<r-1 by have:=hr.two_le;omega) hOD;omega
  have hGeom:r∣G u L:=CompositePrimitiveSupply.prime_dvd_geometric_sum_of_exact_order hL hr hOrd (dvd_refl _)
  have hSig:sig M=G u L*sig R:=by
    rw [hm,sigmul (hC.pow_left _),gpow hu,show L-1+1=L by omega]
  have hSD:r∣sig M:=by rw [hSig];exact hGeom.trans (dvd_mul_right _ _)
  refine ⟨hLt,?_⟩
  by_contra! hFresh
  have hEq:n*sig M=M*W:=(invariant hn h).2.2.1
  have hStock:r∣W:=(hr.dvd_mul.mp (hEq ▸ dvd_mul_of_dvd_right hSD n)).resolve_left hFresh
  exact hFresh (hClosed r hr hStock)

/-- Every power-of-two length ≥4 has a primitive prime for
any odd base ≥3, even when no neutral donor is guaranteed. -/
theorem dyadic_primitive {u:ℕ} (hu:3≤u) (hOdd:Odd u) (j:ℕ):
    ∃r:ℕ,r.Prime∧orderOf (u:ZMod r)=2^(j+2):=by
  let E:=2^(j+1)
  let B:=(u^E+1)/2
  have hE:0<E:=pow_pos (by decide) _
  have hUmod:u^2%4=1:=by
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hOdd) with h1|h3
    · rw [pow_two,Nat.mul_mod,h1]
    · rw [pow_two,Nat.mul_mod,h3]
  have hPow:u^E%4=1:=by
    unfold E
    rw [pow_succ,mul_comm,pow_mul,Nat.pow_mod,hUmod,one_pow]
    decide
  have h2B:2*B=u^E+1:=by
    unfold B
    have hEven:2∣u^E+1:=by
      have h:=Nat.mod_mod_of_dvd (u^E) (by decide:(2:ℕ)∣4)
      rw [hPow] at h
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod,←h]
    exact Nat.mul_div_cancel' hEven
  have hB:1<B:=by
    have hLe:u≤u^E:=Nat.le_pow hE
    omega
  have hBodd:B%2=1:=by
    have h:=congrArg (fun x:ℕ=>x%4) h2B
    rw [Nat.mul_mod,Nat.add_mod,hPow] at h
    have hh:=Nat.mod_lt B (by decide:0<2)
    have he:=Nat.mod_add_div B 2
    omega
  obtain ⟨r,hr,hD⟩:=Nat.exists_prime_and_dvd (show B≠1 by omega)
  have hr2:r≠2:=by
    intro he
    subst r
    have hh:=Nat.mod_eq_zero_of_dvd hD
    omega
  have hDiv:r∣u^E+1:=h2B ▸ dvd_mul_of_dvd_right hD 2
  let _ : Fact r.Prime:=⟨hr⟩
  let _ : Fact (2<r):=⟨by have:=hr.two_le;omega⟩
  have hCast:(u:ZMod r)^E=-1:=by
    have hz:=(ZMod.natCast_eq_zero_iff (u^E+1) r).mpr hDiv
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hTwoE:2*E=2^(j+2):=by unfold E;rw [pow_succ];ring
  have hPowOne:(u:ZMod r)^(2^(j+2))=1:=by
    rw [←hTwoE,mul_comm,pow_mul,hCast]
    norm_num
  obtain ⟨k,hk,hke⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hPowOne)
  have hkEq:k=j+2:=by
    by_contra hne
    have hkL:k≤j+1:=by omega
    have hD:orderOf (u:ZMod r)∣E:=by rw [hke];exact pow_dvd_pow _ hkL
    exact ZMod.neg_one_ne_one (hCast.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hD))
  exact ⟨r,hr,by rw [hke,hkEq]⟩

/-- A primitive prime exists for every length >2 at an odd prime base. -/
theorem odd_base_primitive {u L:ℕ} (hu:u.Prime) (hu3:3≤u) (hL:2<L):
    ∃r:ℕ,r.Prime∧orderOf (u:ZMod r)=L:=by
  by_cases hOdd:∃r:ℕ,r.Prime∧r≠2∧r∣L
  · exact CompositePrimitiveSupply.exists_prime_of_exact_order hu3 (by omega) hOdd
  · push_neg at hOdd
    have hPow:L=2^(v 2 L):=by
      apply Nat.eq_of_factorization_eq (by omega) (pow_pos (by decide:0<(2:ℕ)) _).ne'
      intro r
      change v r L=v r (2^(v 2 L))
      rw [v_qpow Nat.prime_two]
      by_cases he:r=2
      · subst r;simp
      · rw [if_neg he]
        by_cases hr:r.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd (hOdd r hr he)
        · exact Nat.factorization_eq_zero_of_not_prime _ hr
    have he:2≤v 2 L:=by
      by_contra! hNo
      interval_cases (v 2 L) <;> omega
    obtain ⟨r,hr,hOrd⟩:=dyadic_primitive hu3 (hu.odd_of_ne_two (by omega)) (v 2 L-2)
    rw [show v 2 L-2+2=v 2 L by omega,←hPow] at hOrd
    exact ⟨r,hr,hOrd⟩

/-- Every row at an odd base ≥3 has length strictly below the
largest used prime in a sigma-closed reachable state. Odd
and mixed lengths use primitive divisors from the LTS wiki;
pure dyadic lengths use the historical binary layer proof. -/
theorem closed_row_bound {n M W u L R Q:ℕ}
    (hn:0<n) (h:Reach n M W) (hu:u.Prime) (hu3:3≤u)
    (hL:0<L) (hC:u.Coprime R) (hm:M=u^(L-1)*R)
    (hClosed:∀s:ℕ,s.Prime → s∣W → s∣M)
    (hLargest:∀s:ℕ,s.Prime → s∣M → s≤Q)
    (hQ:3≤Q):
    L<Q:=by
  by_cases hSmall:L≤2
  · omega
  obtain ⟨r,hr,hO⟩:=odd_base_primitive (L:=L) hu hu3 (by omega)
  obtain ⟨hLt,hM⟩:=primitive_used hn h hu hr (by omega) hO hC hm hClosed
  exact hLt.trans_le (hLargest r hr hM)

/-- Each distinct divisor >2 of an odd row length demands a
distinct used prime in a no-fresh-stock state. This lower
bounds the number of support primes, with no cutoff. -/
theorem closed_divisor_rank {n M W u L R:ℕ}
    (hn:0<n) (h:Reach n M W) (hu:u.Prime) (hu3:3≤u)
    (hL:0<L) (hC:u.Coprime R) (hm:M=u^(L-1)*R)
    (hClosed:∀s:ℕ,s.Prime → s∣W → s∣M)
    (S:Finset ℕ) (hS:∀d∈S,2<d∧d∣L):
    S.card≤(M.primeFactors.erase u).card:=by
  classical
  have ex(d:ℕ)(hd:d∈S):∃r:ℕ,r.Prime∧orderOf (u:ZMod r)=d:=
    odd_base_primitive hu hu3 (hS d hd).1
  let f(d:ℕ):ℕ:=if hd:d∈S then Classical.choose (ex d hd) else 0
  have hf (d:ℕ) (hd:d∈S):(f d).Prime∧orderOf (u:ZMod (f d))=d:=by
    unfold f
    rw [dif_pos hd]
    exact Classical.choose_spec (ex d hd)
  have hInj:Set.InjOn f ↑S:=by
    intro i hi j hj he
    have hiO:orderOf (u:ZMod (f i))=i:=(hf i hi).2
    have hjO:orderOf (u:ZMod (f j))=j:=(hf j hj).2
    rw [he] at hiO
    exact hiO.symm.trans hjO
  have hM:0<M:=(invariant hn h).1
  have hSub:S.image f⊆M.primeFactors.erase u:=by
    intro r hr
    obtain ⟨d,hd,rfl⟩:=mem_image.mp hr
    obtain ⟨hr,hOrd⟩:=hf d hd
    have hrne:f d≠u:=by
      intro he
      rw [he] at hOrd
      let _ : Fact u.Prime:=⟨hu⟩
      have hzero:(u:ZMod u)=0:=by simp
      rw [hzero,orderOf_zero] at hOrd
      have hh:2<d:=(hS d hd).1
      omega
    have hG:(f d)∣G u L:=CompositePrimitiveSupply.prime_dvd_geometric_sum_of_exact_order
      (by have hh:2<d:=(hS d hd).1;omega) hr hOrd (hS d hd).2
    have hSig:sig M=G u L*sig R:=by rw [hm,sigmul (hC.pow_left _),gpow hu,show L-1+1=L by omega]
    have hD:(f d)∣sig M:=by rw [hSig];exact hG.trans (dvd_mul_right _ _)
    have hUsed:f d∣M:=by
      by_contra! hFresh
      have hEq:n*sig M=M*W:=(invariant hn h).2.2.1
      have hStock:f d∣W:=(hr.dvd_mul.mp (hEq ▸ dvd_mul_of_dvd_right hD n)).resolve_left hFresh
      exact hFresh (hClosed _ hr hStock)
    exact mem_erase.mpr ⟨hrne,Nat.mem_primeFactors.mpr ⟨hr,hUsed,hM.ne'⟩⟩
  rw [←card_image_of_injOn hInj]
  exact card_le_card hSub

#print axioms primitive_used
#print axioms dyadic_primitive
#print axioms odd_base_primitive
#print axioms closed_row_bound
#print axioms closed_divisor_rank
end RevisitClosedPrimitiveBound
