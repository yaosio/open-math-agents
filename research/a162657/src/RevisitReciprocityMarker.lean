import RevisitLargestMarker
import CompositePrimitiveSupply
import TernaryNeutralSupply
namespace RevisitReciprocityMarker
open scoped Nat
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 12000000

/-- At a maximum one-clear state with a cleared target t≡3 mod4,
any odd divisor d>1 whose doubled value divides the t-row length
forces a USED prime r≡1 mod 2d. Primitive order 2d guarantees
that r cannot be a fresh stock prime (quadratic reciprocity).
In particular if t is the largest used prime, 2d<t. -/
theorem odd_double_marker {n M W p t L R d:ℕ} (hn:0<n)
    (h:Reach n M W) (ht:t.Prime) (ht4:t%4=3) (hT:v t W=0)
    (hL:0<L) (hR:0<R) (hC:t.Coprime R) (hm:M=t^(L-1)*R)
    (hd:1<d) (hOdd:Odd d) (hDiv:2*d∣L)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    ∃r:ℕ,r.Prime∧2*d∣r-1∧r∣M:=by
  have h3:3≤t:=by omega
  obtain ⟨ell,hell,hEll⟩:=Nat.exists_prime_and_dvd (show d≠1 by omega)
  have hell2:ell≠2:=by
    intro he
    subst ell
    have hh:=Nat.mod_eq_zero_of_dvd hEll
    have hOdd':d%2=1:=Nat.odd_iff.mp hOdd
    omega
  obtain ⟨r,hr,hOrd⟩:=CompositePrimitiveSupply.exists_prime_of_exact_order (p:=t) (n:=2*d) h3 (by omega)
    ⟨ell,hell,hell2,hEll.trans (dvd_mul_left _ _)⟩
  let _ : Fact r.Prime:=⟨hr⟩
  have hNz:(t:ZMod r)≠0:=by
    intro hz
    rw [hz,orderOf_zero] at hOrd
    omega
  have hOrderD:=ZMod.orderOf_dvd_card_sub_one hNz
  rw [hOrd] at hOrderD
  have hrBig:2*d<r:=by
    have hh:=Nat.le_of_dvd (show 0<r-1 by have :=hr.two_le;omega) hOrderD
    omega
  have hr2:r≠2:=by omega
  have hNe:t≠r:=by
    intro he
    subst r
    exact hNz (by simp)
  have hNeutral:=TernaryNeutralSupply.neutral_of_order_twice_odd ht hr ht4 hr2 hNe hOdd hOrd
  have hGeom:r∣G t L:=CompositePrimitiveSupply.prime_dvd_geometric_sum_of_exact_order (by omega:1<2*d) hr hOrd hDiv
  have hSig:sig M=G t L*sig R:=by
    rw [hm,sigmul (hC.pow_left _),gpow ht,show L-1+1=L by omega]
  have hSigD:r∣sig M:=by rw [hSig];exact hGeom.trans (dvd_mul_right _ _)
  refine ⟨r,hr,hOrderD,?_⟩
  by_contra! hFresh
  have hEq: n*sig M=M*W:=(invariant hn h).2.2.1
  have hStock:r∣W:=(hr.dvd_mul.mp (hEq ▸ dvd_mul_of_dvd_right hSigD n)).resolve_left hFresh
  obtain ⟨_,_,_,hNext⟩:=RevisitFreshBarrier.fresh_barrier hn h ht hr hT hFresh hStock hMax
  exact hNeutral hNext

theorem largest_odd_double_bound {n M W p t L R d:ℕ} (hn:0<n)
    (h:Reach n M W) (ht:t.Prime) (ht4:t%4=3) (hT:v t W=0)
    (hL:0<L) (hR:0<R) (hC:t.Coprime R) (hm:M=t^(L-1)*R)
    (hd:1<d) (hOdd:Odd d) (hDiv:2*d∣L)
    (hLargest:∀r:ℕ, r.Prime → r∣M → r≤t)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    2*d<t:=by
  obtain ⟨r,hr,hD,hM⟩:=odd_double_marker hn h ht ht4 hT hL hR hC hm hd hOdd hDiv hMax
  have hLe:=Nat.le_of_dvd (show 0<r-1 by have :=hr.two_le;omega) hD
  have hRt:=hLargest r hr hM
  omega

/-- If the largest used cleared target is 3 mod 4 and its
row length is even, the odd part is smaller than t/2.
No bound on the binary part is asserted. -/
theorem largest_even_length_odd_part {n M W p t L R:ℕ} (hn:0<n)
    (h:Reach n M W) (ht:t.Prime) (ht4:t%4=3) (hT:v t W=0)
    (hL:0<L) (hR:0<R) (hC:t.Coprime R) (hm:M=t^(L-1)*R)
    (hEven:2∣L) (hLargest:∀r:ℕ,r.Prime → r∣M → r≤t)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    ∃e d:ℕ,0<e∧Odd d∧L=2^e*d∧2*d<t:=by
  let e:=v 2 L
  let d:=ordCompl[2] L
  have he:0<e:=Nat.prime_two.factorization_pos_of_dvd hL.ne' hEven
  have hEq:2^e*d=L:=Nat.ordProj_mul_ordCompl_eq_self L 2
  have hOdd:Odd d:=by
    have hNo:=Nat.not_dvd_ordCompl Nat.prime_two hL.ne'
    apply Nat.odd_iff.mpr
    have hnMod:=Nat.mod_lt d (by decide:0<2)
    by_contra! hz
    have hz0:d%2=0:=by omega
    exact hNo (Nat.dvd_of_mod_eq_zero hz0)
  have hd:0<d:=Nat.pos_of_ne_zero (fun hz=>by rw [hz,mul_zero] at hEq;exact hL.ne' hEq.symm)
  refine ⟨e,d,he,hOdd,hEq.symm,?_⟩
  by_cases h1:d=1
  · omega
  · have hDiv:2*d∣L:=by
      rw [←hEq]
      exact Nat.mul_dvd_mul ((dvd_pow_self 2 he.ne')) (dvd_refl d)
    exact largest_odd_double_bound hn h ht ht4 hT hL hR hC hm (by omega) hOdd hDiv hLargest hMax

#print axioms odd_double_marker
#print axioms largest_odd_double_bound
#print axioms largest_even_length_odd_part
end RevisitReciprocityMarker
