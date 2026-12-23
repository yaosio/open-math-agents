import RoughTargetPool
import OneCarrierDonor
namespace UniformOddTowerSize
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 12000000

/-- A paid squarefree menu gives a size-controlled denominator witness,
not only existence. Its correction factor is uniform in receiver exponents. -/
theorem bounded_menu {P F:Finset ℕ} (hP:PrimeSet P) (hF:PrimeSet F)
    (hDis:Disjoint F P) {q b:ℕ} (hq:q.Prime) (hqP:q∉P)
    (hqF:∀r∈F,r+1<q) (hPay:∀r∈F,r∣sig (q^b))
    (hMenu:∀ j:ℕ→ℕ,(∀p∈P,0<j p ∧ j p≤(P.card+1).factorial)→
      ∃r∈F,∀p∈P,v p (r+1)=j p) (a:ℕ→ℕ) :
    ∃ m:ℕ, 0<m ∧ Den m=q^b*PowProd P a ∧
      m≤(q^b*PowProd P a)*(F.sup id)*PowProd P (fun p=>(P.card+1).factorial+v p (sig (q^b))) := by
  classical
  let U:=insert q P
  have hU:PrimeSet U:=fun p hp=>(mem_insert.mp hp).elim (fun h=>h ▸ hq) (hP p)
  have hCard:U.card=P.card+1:=card_insert_of_notMem hqP
  let x:=fun p=>a p+v p (sig (q^b))
  have hex:∀ p:ℕ,∃j:ℕ,p∈P→0<j ∧ j≤(P.card+1).factorial ∧ QuietAt U p (x p+j+1):=by
    intro p
    by_cases hp:p∈P
    · obtain ⟨j,hj,hB,hQuiet⟩:=OneCarrierWindow.quiet_window hU (mem_insert_of_mem hp) (x p)
      exact ⟨j,fun _=>⟨hj,by simpa only [hCard] using hB,hQuiet⟩⟩
    · exact ⟨0,fun h=>False.elim (hp h)⟩
  choose j hj using hex
  obtain ⟨r,hrF,hJ⟩:=hMenu j (fun p hp=>⟨(hj p hp).1,(hj p hp).2.1⟩)
  have hr:=hF r hrF
  have hrP:r∉P:=fun h=>Finset.disjoint_left.mp hDis hrF h
  have hrq:r≠q:=by have:=hqF r hrF;omega
  let e:=fun p=>x p+j p
  have hR:(sig (PowProd P e)).Coprime (BaseProd U):=by
    rw [sigma_product hP]
    exact Nat.Coprime.prod_left (fun p hp=>(hj p hp).2.2)
  have hOld:∀p,0<v p (Den (q^b))→p=q:=by
    intro p hp
    rw [OneCarrierDonor.den_prime_pow hq,v_qpow hq] at hp
    by_contra hne
    simp [hne] at hp
  have hEq:∀p∈P,e p=a p+v p (sig (q^b))+v p (sig (r^1)):=by
    intro p hp
    rw [pow_one,sigprime hr,hJ p hp]
  have hQuiet:∀p,p∈P ∨ 0<v p (Den (q^b))→v p (sig (PowProd P e))=0:=by
    intro p hp
    have hu:p∈U:=hp.elim mem_insert_of_mem (fun hp=> (hOld p hp).symm ▸ mem_insert_self q P)
    exact factorization_coprime_zero (hU p hu) ((Nat.coprime_prod_right_iff.mp hR) p hu).symm
  have hmr:(q^b).Coprime r:=((Nat.coprime_primes hq hr).mpr hrq.symm).pow_left _
  have hmP:∀p∈P,(q^b).Coprime p:=fun p hp=>((Nat.coprime_primes hq (hP p hp)).mpr (fun h=>hqP (h.symm ▸ hp))).pow_left _
  have hqr:v q (sig (r^1))=0:=by
    rw [pow_one,sigprime hr]
    exact Nat.factorization_eq_zero_of_not_dvd (fun hd=>Nat.not_le_of_gt (hqF r hrF) (Nat.le_of_dvd (Nat.succ_pos _) hd))
  obtain ⟨hPos,hDen⟩:=OneCarrierCore.funded_product hP (pow_pos hq.pos _) hr hrP hmr hmP (by simpa using hPay r hrF) a e hEq
    (fun p hp=>by rw [hOld p hp];exact hqr) hQuiet
  rw [pow_one] at hPos hDen
  have hE:∀p∈P,e p≤a p+((P.card+1).factorial+v p (sig (q^b))):=by
    intro p hp
    have hh:=(hj p hp).2.1
    unfold e x
    omega
  have hPow:PowProd P e≤PowProd P a*PowProd P (fun p=>(P.card+1).factorial+v p (sig (q^b))):=by
    unfold PowProd
    rw [←prod_mul_distrib]
    apply prod_le_prod'
    intro p hp
    rw [←pow_add]
    exact Nat.pow_le_pow_right (hP p hp).pos (hE p hp)
  refine ⟨q^b*r*PowProd P e,hPos,hDen.trans (by rw [OneCarrierDonor.den_prime_pow hq]),?_⟩
  calc
    _≤q^b*(F.sup id)*(PowProd P a*PowProd P (fun p=>(P.card+1).factorial+v p (sig (q^b)))):=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_sup (f:=id) hrF)) hPow
    _=_:=by ring

theorem carry_active {r s d L:ℕ} (hr:r.Prime) (hr2:r≠2) (hs:1<s)
    (hd:0<d) (hL:0<L) (hPay:r∣G s d) (hDiv:d∣L):
    v r (G s L)=v r (G s d)+v r (L/d):=by
  obtain ⟨k,hk⟩:=hDiv
  have hk0:0<k:=by by_contra h;rw [show k=0 by omega,mul_zero] at hk;omega
  have hPower:1<s^d:=by simpa using Nat.pow_lt_pow_left hs hd.ne'
  have hD:r∣s^d-1:=by rw [←G_sub_one s d hs.le];exact dvd_mul_of_dvd_right hPay _
  have hMod:s^d%r=1:=by
    have hEq: s^d≡1 [MOD r]:=(Nat.modEq_iff_dvd' hPower.le).mpr hD |>.symm
    change s^d%r=1%r at hEq
    rwa [Nat.mod_eq_of_lt hr.one_lt] at hEq
  have hNot:¬r∣s^d:=by intro h; have hZ:=Nat.mod_eq_zero_of_dvd h;omega
  have hLTE:=lte_pow_sub_one hr (hr.odd_of_ne_two hr2) hPower hD hNot hk0.ne'
  rw [←G_sub_one (s^d) k hPower.le] at hLTE
  change v r ((s^d-1)*G (s^d) k)=v r (s^d-1)+v r k at hLTE
  rw [v_mul (by omega :0<s^d-1) (Gpos _ _ hk0)] at hLTE
  have hv:v r (G (s^d) k)=v r k:=by omega
  rw [hk,G_times,v_mul (Gpos _ _ hd) (Gpos _ _ hk0),hv,Nat.mul_div_cancel_left k hd]


/-- Exact p-adic ceiling in a negative residue class: when q+1 has
p-valuation one, an odd donor exponent costs only v_p(b+1)+1. -/
theorem negative_charge {p q b:ℕ} (hp:p.Prime) (hq:q.Prime) (hb:Odd b)
    (hMod:v p (q+1)=1) (h4:q%4=1) :v p (sig (q^b))≤v p (b+1)+1:=by
  rw [gpow hq]
  by_cases h2:p=2
  · subst p
    have hq2:q%2=1:=by omega
    rw [PowerBank.exact_geom_one Nat.prime_two hq (by omega) hq2 h4]
    omega
  have hd:2∣b+1:=even_iff_two_dvd.mp (by obtain ⟨k,hk⟩:=hb;exact ⟨k+1,by omega⟩:Even (b+1))
  have hD:p∣G q 2:=by
    rw [show G q 2=q+1 by simp [G,Finset.sum_range_succ,add_comm]]
    exact (hp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mpr (by change 1≤v p (q+1);rw [hMod])
  have h:=carry_active hp h2 hq.one_lt (by decide : 0<2) (by omega : 0<b+1) hD hd
  rw [show G q 2=q+1 by simp [G,Finset.sum_range_succ,add_comm],hMod] at h
  have hL:0<(b+1)/2:=Nat.div_pos (by obtain ⟨k,hk⟩:=hb;omega) (by decide)
  have hDiv:(b+1)/2∣b+1:=Nat.div_dvd_of_dvd hd
  have hV:=((Nat.factorization_le_iff_dvd hL.ne' (Nat.succ_ne_zero b))).mpr hDiv p
  change v p ((b+1)/2)≤v p (b+1) at hV
  omega

/-- Little overhead: the only growth in the multiplier is the old
target-smooth part of the new exponent plus one. -/
theorem odd_size {P F:Finset ℕ} (hP:PrimeSet P) (hF:PrimeSet F)
    (hDis:Disjoint F P) {q b:ℕ} (hq:q.Prime) (hqP:q∉P)
    (hqF:∀r∈F,r+1<q) (hPay:∀r∈F,r∣sig (q^b))
    (hMenu:∀ j:ℕ→ℕ,(∀p∈P,0<j p ∧ j p≤(P.card+1).factorial)→
      ∃r∈F,∀p∈P,v p (r+1)=j p)
    (hb:Odd b) (hMod:∀p∈P,v p (q+1)=1) (h4:q%4=1) (a:ℕ→ℕ):
    ∃ m:ℕ,0<m ∧ Den m=q^b*PowProd P a ∧
      m≤(q^b*PowProd P a)*((F.sup id)*PowProd P (fun _=>(P.card+1).factorial+1))*
         PowProd P (fun p=>v p (b+1)) := by
  obtain ⟨m,hm,hDen,hBound⟩:=bounded_menu hP hF hDis hq hqP hqF hPay hMenu a
  have he:PowProd P (fun p=>(P.card+1).factorial+v p (sig (q^b)))≤
      PowProd P (fun _=>(P.card+1).factorial+1)*PowProd P (fun p=>v p (b+1)):=by
    unfold PowProd
    rw [←prod_mul_distrib]
    apply prod_le_prod'
    intro p hp
    rw [←pow_add]
    have hh:=negative_charge (hP p hp) hq hb (hMod p hp) h4
    apply Nat.pow_le_pow_right (hP p hp).pos
    change (P.card+1).factorial+v p (sig (q^b))≤(P.card+1).factorial+1+v p (b+1)
    omega
  refine ⟨m,hm,hDen,?_⟩
  calc
    _≤(q^b*PowProd P a)*(F.sup id)*
      (PowProd P (fun _=>(P.card+1).factorial+1)*PowProd P (fun p=>v p (b+1))):=
      hBound.trans (Nat.mul_le_mul_left _ he)
    _=_:=by ring

#print axioms bounded_menu
#print axioms negative_charge
#print axioms odd_size
end UniformOddTowerSize
