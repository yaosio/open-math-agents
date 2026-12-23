import UniformOddTowerSize
namespace UniformOddTowerClass
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 12000000

/-- One coprime prime class gives a uniform polynomial witness-size
bound for every odd source exponent and every receiver exponent vector. -/
theorem uniform_class {P:Finset ℕ} (hP:PrimeSet P) :
    ∃ C N z B:ℕ,0<N ∧ z.Coprime N ∧ 0<B ∧
      ∀q, q.Prime→C<q→q≡z [MOD N]→ q∉P ∧
       (∀p∈P,q≡p-1 [MOD p]) ∧
       ∀ (a:ℕ→ℕ) b,Odd b→ ∃m,0<m ∧ Den m=q^b*PowProd P a ∧
       m≤(q^b*PowProd P a)*B*PowProd P (fun p=>v p (b+1)) :=by
  classical
  let S:=insert 2 P
  let K:=(P.card+1).factorial
  have hS:PrimeSet S:=by intro p hp;rcases mem_insert.mp hp with rfl|hp;exact Nat.prime_two;exact hP p hp
  obtain ⟨F,hF,hDis,hMenu⟩:=RoughTargetPool.finite_pool hS (Nat.factorial_pos (P.card+1))
  let R:=PowProd F (fun _=>1)
  let M:=PowProd S (fun _=>2)
  have hR:0<R:=A162657SquarefreeProfileClass.pow_prod_pos hF _
  have hM:0<M:=A162657SquarefreeProfileClass.pow_prod_pos hS _
  have hRM:R.Coprime M:=by
    unfold R M PowProd
    apply Nat.Coprime.prod_left
    intro r hr
    apply Nat.Coprime.prod_right
    intro p hp
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes (hF r hr) (hS p hp)).mpr (fun h=>disjoint_left.mp hDis hr (h.symm ▸ hp))
  obtain ⟨w,hw,hW⟩:=SquarefreeMixedProfile.mixed_crt hS (fun _=>1)
  let y:=Nat.chineseRemainder hRM (R-1) w
  have hY:y.val.Coprime (R*M):=
    (A162657SquarefreeProfileClass.coprime_modEq y.prop.1
      (A162657SquarefreeProfileClass.coprime_predecessor R hR)).mul_right
      (A162657SquarefreeProfileClass.coprime_modEq y.prop.2 hw)
  have hFpos:0<F.sup id:=by
    obtain ⟨r,hr,_⟩:=hMenu (fun _=>1) (fun p hp=>⟨by decide,Nat.succ_le_of_lt (Nat.factorial_pos _)⟩)
    exact (hF r hr).pos.trans_le (le_sup (f:=id) hr)
  refine ⟨max (F.sup id+1) (S.sup id),R*M,y.val,
    (F.sup id)*PowProd P (fun _=>K+1),Nat.mul_pos hR hM,hY,
    Nat.mul_pos hFpos (A162657SquarefreeProfileClass.pow_prod_pos hP _),?_⟩
  intro q hq hqC hqY
  have hqS:q∉S:=fun h=>not_lt_of_ge ((le_sup (f:=id) h).trans (le_max_right _ _)) hqC
  have hqP:q∉P:=fun h=>hqS (mem_insert_of_mem h)
  have hqW:∀p∈S,q≡p-1 [MOD p^2]:=by
    intro p hp
    have h1:=((hqY.of_dvd (dvd_mul_left M R)).trans y.prop.2).of_dvd (dvd_prod_of_mem (fun p=>p^2) hp)
    have h2:=h1.trans (hW p hp)
    simpa [SquarefreeMixedProfile.res] using h2
  refine ⟨hqP,fun p hp=>(hqW p (mem_insert_of_mem hp)).of_dvd (dvd_pow_self _ (by decide)),?_⟩
  intro a b hb
  have hq4:q%4=1:=by simpa [Nat.ModEq] using hqW 2 (mem_insert_self _ _)
  have hqV:∀p∈P,v p (q+1)=1:=by
    intro p hp
    apply SquarefreeMixedProfile.exact_mixed (hP p hp) (by omega : 1=0→p≠2)
    simpa [SquarefreeMixedProfile.res] using hqW p (mem_insert_of_mem hp)
  have hPay:∀r∈F,r∣sig (q^b):=by
    intro r hr
    have hqR: q≡R-1 [MOD R]:=(hqY.of_dvd (dvd_mul_right R M)).trans y.prop.1
    have hd:r∣R:=by simpa [R,PowProd] using dvd_prod_of_mem (fun r:ℕ=>r) hr
    have h0: q+1≡0 [MOD R]:=by
      have h:=hqR.add (Nat.ModEq.refl 1)
      rw [Nat.sub_add_cancel (show 1≤R by omega)] at h
      exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl R))
    have hPay:r∣q+1:=hd.trans (Nat.modEq_zero_iff_dvd.mp h0)
    have hPay2:r∣G q 2:=by simpa [G,Finset.sum_range_succ,add_comm] using hPay
    rw [gpow hq]
    obtain ⟨k,hk⟩:=hb
    rw [show b+1=2*(k+1) by omega]
    exact period_funding hPay2
  have hDisP:Disjoint F P:=disjoint_left.mpr (fun r hr hp=>disjoint_left.mp hDis hr (mem_insert_of_mem hp))
  have hMenuP:∀j:ℕ→ℕ,(∀p∈P,0<j p ∧ j p≤K)→∃r∈F,∀p∈P,v p (r+1)=j p:=by
    intro j hj
    let j':ℕ→ℕ:=fun p=>if p∈P then j p else 1
    obtain ⟨r,hr,hv⟩:=hMenu j' (by intro p hp;by_cases h:p∈P;simpa [j',h] using hj p h; simpa [j',h,K] using Nat.succ_le_of_lt (Nat.factorial_pos (P.card+1)))
    exact ⟨r,hr,fun p hp=>by simpa [j',hp] using hv p (mem_insert_of_mem hp)⟩
  exact UniformOddTowerSize.odd_size hP hF hDisP hq hqP
    (fun r hr=>by have hh:r≤F.sup id:=le_sup (f:=id) hr;have hh':F.sup id+1≤max (F.sup id+1) (S.sup id):=le_max_left _ _;omega)
    hPay hMenuP hb hqV hq4 a
#print axioms uniform_class
end UniformOddTowerClass
