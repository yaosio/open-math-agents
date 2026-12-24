import RevisitPricedCoupon
namespace RevisitGlobalTwoCoupons
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

/-- A binary unit coupon can avoid the return order factors of
ANY finite collection, while also avoiding numerator charges at
all larger prime divisors of the prescribed modulus. CRT uses
residue 2 at every odd prime other than p, and 7 mod 8 at 2. -/
theorem avoids_modulus {p B N:ℕ} (hp:p.Prime) (hp3:3≤p) (hB:0<B):
    ∃r L:ℕ,N<r∧r.Prime∧0<L∧L.Coprime B∧
      v p (sig r)=1∧r∣G 2 L∧
      (∀q:ℕ,q.Prime→p<q→q∣B→¬q∣sig r):=by
  classical
  let S:=(B.primeFactors.erase 2).erase p
  let M:=∏s∈S,s
  have hS (s:ℕ) (hs:s∈S):s.Prime∧s≠2∧s≠p:=by
    have h:=mem_erase.mp hs
    have h':=mem_erase.mp h.2
    exact ⟨(Nat.mem_primeFactors.mp h'.2).1,h'.1,h.1⟩
  have hM:0<M:=Finset.prod_pos (fun s hs=>(hS s hs).1.pos)
  have hM2:(2:ℕ).Coprime M:=by
    apply Nat.Coprime.prod_right
    intro s hs
    exact (Nat.coprime_primes Nat.prime_two (hS s hs).1).mpr (hS s hs).2.1.symm
  have hMp:p.Coprime M:=by
    apply Nat.Coprime.prod_right
    intro s hs
    exact (Nat.coprime_primes hp (hS s hs).1).mpr (hS s hs).2.2.symm
  let T:Finset ℕ:={2,p}
  have hT:PrimeSet T:=by
    intro s hs
    simp [T] at hs
    rcases hs with rfl|rfl
    · decide
    · exact hp
  let j:=fun s:ℕ=>if s=2 then 3 else 1
  obtain ⟨x,hx,hX⟩:=SquarefreeMixedProfile.mixed_crt hT j
  let D:=PowProd T (fun s=>j s+1)
  have hD:0<D:=pow_prod_pos hT _
  have hDM:D.Coprime M:=by
    unfold D PowProd
    apply Nat.Coprime.prod_left
    intro s hs
    simp [T] at hs
    rcases hs with rfl|rfl
    · exact hM2.pow_left _
    · exact hMp.pow_left _
  let y:=Nat.chineseRemainder hDM.symm 2 x
  have hy:y.val.Coprime (M*D):=
    (A162657SquarefreeProfileClass.coprime_modEq y.prop.1 hM2).mul_right
      (A162657SquarefreeProfileClass.coprime_modEq y.prop.2 hx)
  obtain ⟨r,hrN,hr,hrY⟩:=Nat.forall_exists_prime_gt_and_modEq (N+p+B+2)
    (Nat.mul_pos hM hD).ne' hy
  have hV (s:ℕ) (hs:s∈T):v s (r+1)=j s:=by
    have hR:=((hrY.of_dvd (dvd_mul_left D M)).trans y.prop.2)
    have hh:=((hR.of_dvd (dvd_prod_of_mem _ hs)).trans (hX s hs))
    exact SquarefreeMixedProfile.exact_mixed (hT s hs) (fun h=>False.elim (by unfold j at h;split at h <;> omega)) hh
  have hr8:r%8=7:=by
    have hv:v 2 (r+1)=3:=by simpa [j] using hV 2 (by simp [T])
    have hD8:(2:ℕ)^3∣r+1:=Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r) |>.mpr (by change 3≤v 2 (r+1);omega)
    norm_num at hD8
    omega
  have hr4:r%4=3:=by omega
  have hrP:v p (r+1)=1:=by simpa [j,show p≠2 by omega] using hV p (by simp [T])
  have hRes (s:ℕ) (hs:s∈S):r≡2 [MOD s]:=
    ((hrY.of_dvd (dvd_mul_right M D)).trans y.prop.1).of_dvd (dvd_prod_of_mem _ hs)
  have hC:(r/2).Coprime B:=by
    apply Nat.coprime_of_dvd
    intro t ht htL htB
    have htR:t∣r-1:=by rw [show r-1=2*(r/2) by omega];exact dvd_mul_of_dvd_right htL _
    by_cases ht2:t=2
    · subst t
      have hh:=Nat.mod_eq_zero_of_dvd htL
      omega
    by_cases htp:t=p
    · subst t
      have hPlus:p∣r+1:=(hp.dvd_iff_one_le_factorization (Nat.succ_ne_zero r)).mpr (by change 1≤v p (r+1);omega)
      have hTwo:=Nat.dvd_sub hPlus htR
      rw [show r+1-(r-1)=2 by omega] at hTwo
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hTwo
    · have htS:t∈S:=by simp [S,ht2,htp,Nat.mem_primeFactors.mpr ⟨ht,htB,hB.ne'⟩]
      have hmod:r≡1 [MOD t]:=(Nat.modEq_iff_dvd' (by omega :1≤r)).mpr htR |>.symm
      have hh:1%t=2%t:=hmod.symm.trans (hRes t htS)
      have ht3:2<t:=by have:=ht.two_le;omega
      rw [Nat.mod_eq_of_lt ht.one_lt,Nat.mod_eq_of_lt ht3] at hh
      omega
  let _ : Fact r.Prime := ⟨hr⟩
  have hLeg:legendreSym r 2=1:=by
    rw [legendreSym.at_two (by omega),ZMod.χ₈_nat_eq_if_mod_eight]
    omega
  have hPow:=(legendreSym.eq_pow r 2).symm
  rw [hLeg] at hPow
  have hMod:2^(r/2)≡1 [MOD r]:=(ZMod.natCast_eq_natCast_iff _ _ r).mp (by push_cast;simpa using hPow)
  have hF:r∣2^(r/2)-1:=(mod_one_iff_dvd_sub_one hr.one_lt (pow_pos (by decide) _)).mp
    (by simpa [Nat.ModEq,Nat.mod_eq_of_lt hr.one_lt] using hMod)
  have hFund:r∣G 2 (r/2):=by
    rw [←G_sub_one _ _ (by decide:1≤2)] at hF
    simpa using hF
  refine ⟨r,r/2,by omega,hr,by omega,hC,by rwa [sigprime hr],hFund,?_⟩
  intro q hq hpq hqB hBad
  have hqS:q∈S:=by simp [S,show q≠2 by omega,hpq.ne',Nat.mem_primeFactors.mpr ⟨hq,hqB,hB.ne'⟩]
  rw [sigprime hr] at hBad
  have hh: r+1≡3 [MOD q]:=(hRes q hqS).add (Nat.ModEq.refl 1)
  have hDiv:q∣3:=Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr hBad))
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hDiv

#print axioms avoids_modulus
end RevisitGlobalTwoCoupons

namespace RevisitGlobalTwoCoupons
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset

/-- Coprimality to the full Fermat return length is enough
to force the binary row neutral. -/
theorem quiet_binary {q L:ℕ} (hq:q.Prime) (hq3:3≤q) (hC:L.Coprime (q-1)):
    ¬q∣G 2 L:=by
  obtain ⟨g,hg,hGate,_⟩:=RevisitRankNeutral.exact_return Nat.prime_two hq (by omega)
  intro h
  have h1:g∣L:=(hGate _).mp h
  have h2:g∣q-1:=(hGate _).mp (UniformTwoParityLayers.binary_fermat hq hq3)
  have hEq:=Nat.eq_one_of_dvd_coprimes hC h1 h2
  omega

theorem prime_coupon {p r L:ℕ} (hp:p.Prime) (hp3:3≤p) (hr:r.Prime) (hpr:p<r) (hL:0<L)
    (hC:L.Coprime (p-1)) (hP:v p (sig r)=1) (hPaid:r∣G 2 L):
    RevisitPricedCoupon.Coupon p r (L-1) L r:=by
  refine ⟨hL,hr.pos,(Nat.coprime_primes hr hp).mpr hpr.ne',(Nat.coprime_primes hr Nat.prime_two).mpr (by omega),
    ?_,dvd_mul_of_dvd_left hPaid _,by omega,?_⟩
  · intro s hs hd
    have hEq: s=r:=(Nat.prime_dvd_prime_iff_eq hs hr).mp hd
    subst s
    have hA:r≤2^r:=r.lt_two_pow_self.le
    have hB:2^r≤p^r:=Nat.pow_le_pow_left (by omega) _
    exact hA.trans (hB.trans (Nat.pow_le_pow_right hp.pos (by omega)))
  · rw [hP,show v p (G 2 L)=0 from Nat.factorization_eq_zero_of_not_dvd (quiet_binary hp hp3 hC),add_zero]

/-- TWO fixed prime coupons suffice for every larger source
prime simultaneously. Construct the second to avoid all larger
prime divisors of the first numerator and their Fermat periods.
This supplies an explicit finite-menu proof of uniform threshold
without taking the maximum of separate pairwise constructions. -/
theorem two_global_coupons {p:ℕ} (hp:p.Prime) (hp3:3≤p):
    ∃r L s M:ℕ,RevisitPricedCoupon.Coupon p r (L-1) L r∧
      RevisitPricedCoupon.Coupon p s (M-1) M s∧
        (∀q:ℕ,q.Prime→q∣(G 2 L*sig r).gcd (G 2 M*sig s)→q≤p):=by
  obtain ⟨r,L,hpr,hr,hL,hLC,hRp,hRF,_⟩:=avoids_modulus hp hp3 (N:=p) (B:=p-1) (by omega)
  let A:=G 2 L*sig r
  have hA:0<A:=Nat.mul_pos (Gpos _ _ hL) (sig_pos hr.pos)
  let T:=A.primeFactors
  let C:=∏t∈T,(t-1)
  have hC:0<C:=Finset.prod_pos (by intro t ht;have hh: t.Prime:=(Nat.mem_primeFactors.mp ht).1;exact Nat.sub_pos_of_lt hh.one_lt)
  let B:=(p-1)*A*C
  have hB:0<B:=Nat.mul_pos (Nat.mul_pos (by omega) hA) hC
  obtain ⟨s,M,hps,hs,hM,hMC,hSp,hSF,hQuiet⟩:=avoids_modulus hp hp3 (N:=p) hB
  have hMC':M.Coprime (p-1):=hMC.of_dvd_right (by unfold B;exact (dvd_mul_right _ A).trans (dvd_mul_right _ C))
  refine ⟨r,L,s,M,prime_coupon hp hp3 hr hpr hL hLC hRp hRF,prime_coupon hp hp3 hs hps hM hMC' hSp hSF,?_⟩
  intro q hq hDiv
  by_contra! hpq
  have hqA:q∣A:=(Nat.dvd_gcd_iff.mp hDiv).1
  have hqN:q∣G 2 M*sig s:=(Nat.dvd_gcd_iff.mp hDiv).2
  have hqB:q∣B:=by unfold B;exact (dvd_mul_of_dvd_right hqA _).trans (dvd_mul_right _ C)
  have hqT:q∈T:=Nat.mem_primeFactors.mpr ⟨hq,hqA,hA.ne'⟩
  have hqC:q-1∣C:=dvd_prod_of_mem _ hqT
  have hqB':q-1∣B:=hqC.trans (dvd_mul_left _ _)
  have hCC:M.Coprime (q-1):=hMC.of_dvd_right hqB'
  exact (hq.dvd_mul.mp hqN).elim (quiet_binary hq (by omega) hCC) (hQuiet q hq hpq hqB)

#print axioms quiet_binary
#print axioms prime_coupon
#print axioms two_global_coupons
end RevisitGlobalTwoCoupons
