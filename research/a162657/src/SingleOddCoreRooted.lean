import IntegralBlockPruning
import CriticalSquarefreePaths
namespace SingleOddCoreRooted
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset ThresholdDeletion DenominatorDeletion CriticalSquarefreePaths IntegralBlockPruning
open scoped BigOperators
set_option maxHeartbeats 12000000

/-- If only one auxiliary prime is powered and this prime is odd, it
cannot belong to an autonomous off-target block in a subset-minimal
witness whose target primes are above three. All other auxiliaries
are allowed, arbitrarily many, at exponent one. -/
theorem no_autonomous_odd_core {Q T U:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (hU:U⊆Q) (hDis:Disjoint U T) (a t:ℕ→ℕ) (ht:∀p∈T,0<t p)
    (hLarge:∀p∈T,3<p) (hD:Den (PowProd Q a)=PowProd T t)
    (hMin:irreducible Q T a t) {r:ℕ} (hr:r∈U) (hr3:3≤r)
    (hSq:∀p∈Q,p∉T→p≠r→a p=1)
    (hNo:∀p∈U,loss (weight a) (Q\U) p=0):False:=by
  have hrQ:r∈Q:=hU hr
  obtain ⟨K,hK,hInt⟩:=autonomous_integral hQ hT hU hDis a t hD hNo
  let S:Finset ℕ:=(U.erase r).erase 2
  let b:=if 2∈U then 1 else 0
  have hSU:S⊆U:=fun p hp=>(mem_erase.mp (mem_erase.mp hp).2).2
  have hSP:PrimeSet S:=fun p hp=>hQ p (hU (hSU hp))
  have hSO:∀p∈S,3≤p:=by
    intro p hp
    have hp2: p≠2:=(mem_erase.mp hp).1
    have hh:2≤p:=(hSP p hp).two_le
    omega
  have hrS:r∉S:=fun h=>(mem_erase.mp (mem_erase.mp h).2).1 rfl
  have hSexp:∀p∈S,a p=1:=by
    intro p hp
    exact hSq p (hU (hSU hp)) (fun h=>disjoint_left.mp hDis (hSU hp) h) (mem_erase.mp (mem_erase.mp hp).2).1
  have hProdS:PowProd S a=BaseProd S:=by
    unfold PowProd BaseProd
    apply prod_congr rfl
    intro p hp
    rw [hSexp p hp,pow_one]
  have hB:b≤1:=by unfold b;split <;> omega
  have hr2:r≠2:=by omega
  have hProd:PowProd U a=(2^b*r^a r)*BaseProd S:=by
    by_cases h2:2∈U
    · have h2R:2∈U.erase r:=mem_erase.mpr ⟨hr2.symm,h2⟩
      have ha2:a 2=1:=hSq 2 (hU h2) (fun h=>disjoint_left.mp hDis h2 h) hr2.symm
      have hEq:U=insert r (insert 2 S):=by
        have hh:insert 2 S=U.erase r:=insert_erase h2R
        rw [hh,insert_erase hr]
      have h2n:2∉S:=fun h=>(mem_erase.mp h).1 rfl
      have hrn:r∉insert 2 S:=by simp [hr2,hrS]
      calc
        _=PowProd (insert r (insert 2 S)) a:=congrArg (fun Q=>PowProd Q a) hEq
        _=r^a r*(2^a 2*PowProd S a):=by rw [PowProd,prod_insert hrn,prod_insert h2n];rfl
        _=_:=by rw [ha2,hProdS,show b=1 by simp [b,h2]];ring
    · have hEq:S=U.erase r:=erase_eq_of_notMem (fun h=>h2 (mem_erase.mp h).2)
      have hUr:U=insert r S:=by rw [hEq, insert_erase hr]
      calc
        _=PowProd (insert r S) a:=congrArg (fun Q=>PowProd Q a) hUr
        _=r^a r*PowProd S a:=by rw [PowProd,prod_insert hrS];rfl
        _=_:=by rw [hProdS,show b=0 by simp [b,h2],pow_zero,one_mul]
  have hK4:=OddPoweredIntegralBound.integral_cap (hQ r hrQ) hr3 hSP hSO hrS hB hK (by simpa [hProd] using hInt)
  have hSmall:∀p∈Q,p∉U→p≤3→a p=1:=by
    intro p hp hn hp3
    exact hSq p hp (fun h=>by have hh:=hLarge p h;omega) (fun h=>hn (h.symm ▸ hr))
  obtain ⟨V,hVN,hVU,hVT,hV⟩:=low_index_removable hQ hT hU ⟨r,hr⟩ hDis a t ht hLarge hD hK hK4 hInt hSmall
  exact hMin V hVN hVU hVT hV
/-- In the same setting, the sole powered odd auxiliary prime is
bounded by the target prime rows themselves, regardless of its own
exponent. A direct finite prime-candidate bound. -/
theorem rooted_bound {Q T:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ht:∀p∈T,0<t p) (hLarge:∀p∈T,3<p)
    (hD:Den (PowProd Q a)=PowProd T t) (hMin:irreducible Q T a t)
    {r B:ℕ} (hr:r∈Q) (hrT:r∉T) (hr3:3≤r) (hB:3≤B)
    (hSq:∀p∈Q,p∉T→p≠r→a p=1)
    (hCore:∀p∈T,p≤B ∧ ∀ s,s.Prime→(s∣G p (a p+1))→s≤B):r≤B:=by
  by_contra! hRB
  let U:=Q.filter (fun p=>B<p)
  have hU:U⊆Q:=filter_subset _ _
  have hrU:r∈U:=mem_filter.mpr ⟨hr,hRB⟩
  have hDis:Disjoint U T:=disjoint_left.mpr (by intro p hp hpt;exact not_lt_of_ge (hCore p hpt).1 (mem_filter.mp hp).2)
  apply no_autonomous_odd_core hQ hT hU hDis a t ht hLarge hD hMin hrU hr3 hSq
  intro s hs
  have ⟨hsQ,hsB⟩:=mem_filter.mp hs
  unfold loss
  apply sum_eq_zero
  intro p hp
  have ⟨hpQ,hpn⟩:=mem_sdiff.mp hp
  have hpB:p≤B:=by by_contra! hh;exact hpn (mem_filter.mpr ⟨hpQ,hh⟩)
  unfold weight
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hDiv
  by_cases hpT:p∈T
  · exact not_lt_of_ge ((hCore p hpT).2 s (hQ s hsQ) hDiv) hsB
  · have hpr:p≠r:=by omega
    rw [hSq p hpQ hpT hpr,show G p (1+1)=p+1 by simp [G,Finset.sum_range_succ,add_comm]] at hDiv
    have hsLe:=Nat.le_of_dvd (Nat.succ_pos p) hDiv
    have heq:s=p+1:=by omega
    by_cases hp2:p=2
    · omega
    · have hpOdd:=Nat.odd_iff.mp ((hQ p hpQ).odd_of_ne_two hp2)
      have hsOdd:=Nat.odd_iff.mp ((hQ s hsQ).odd_of_ne_two (by omega))
      omega
#print axioms rooted_bound
#print axioms no_autonomous_odd_core
end SingleOddCoreRooted
