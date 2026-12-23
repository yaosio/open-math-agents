import RootPairCoupon
import PairGateContraction
namespace RootPairObstruction
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 10000000
-- Historical SelfCoupon.low_root, retained as the premise for the stronger collision analysis.
/-- Any source return L>=2 has a prime factor whose successor has
p-charge at most one. This uses only the mod-p^2 geometric sum. -/
theorem low_root {p L : ℕ} (hp : p.Prime) (hP : 2<p) (hL : 2≤L) :
    ∃ r : ℕ,r.Prime ∧ r∣G p L ∧ v p (r+1)≤1 := by
  classical
  let F:=G p L
  have hF : 0<F := Gpos _ _ (by omega)
  by_contra! h
  have hBad : ∀ r∈F.primeFactors,(r:ZMod (p^2))=-1 := by
    intro r hr
    have hd := Nat.mem_primeFactors.mp hr
    have hV := h r hd.1 hd.2.1
    have hD := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr (show 2≤v p (r+1) by omega)
    have hZ := (ZMod.natCast_eq_zero_iff (r+1) (p^2)).mpr hD
    push_cast at hZ
    exact eq_neg_of_add_eq_zero_left hZ
  have hSquare : (F:ZMod (p^2))^2=1 := by
    have hFac := Nat.prod_primeFactors_pow_factorization hF.ne'
    conv_lhs => rw [hFac]
    push_cast
    rw [←Finset.prod_pow]
    apply Finset.prod_eq_one
    intro r hr
    rw [hBad r hr,←pow_mul,mul_comm,pow_mul]
    norm_num
  have hMod : (F:ZMod (p^2))=1+p := by
    have hEq : F=G p 2+p^2*G p (L-2) := by unfold F;rw [←Gadd,show 2+(L-2)=L by omega]
    rw [hEq]
    push_cast
    have hz : (p:ZMod (p^2))^2=0 := by
      have hh := (ZMod.natCast_eq_zero_iff (p^2) (p^2)).mpr (dvd_refl _)
      exact_mod_cast hh
    rw [hz,zero_mul,add_zero]
    simp [G,Finset.sum_range_succ,add_comm]
  rw [hMod] at hSquare
  have h2p : ((2*p:ℕ):ZMod (p^2))=0 := by
    have hz : (p:ZMod (p^2))^2=0 := by
      have hh := (ZMod.natCast_eq_zero_iff (p^2) (p^2)).mpr (dvd_refl _)
      exact_mod_cast hh
    push_cast
    linear_combination hSquare-hz
  have hD := (ZMod.natCast_eq_zero_iff (2*p) (p^2)).mp h2p
  have hh : p∣2 := Nat.dvd_of_mul_dvd_mul_right hp.pos (by simpa [pow_two,mul_comm] using hD)
  exact (not_le_of_gt hP) (Nat.le_of_dvd (by decide) hh)


/-- Any prime factor of an odd shifted row that avoids the amplifier
is eligible; the q target is excluded by its quiet shifted row. -/
theorem eligible {p q a T r:ℕ} (hp:p.Prime) (_hq:q.Prime) (hp3:3≤p)
    (hOdd:Odd (a+2)) (hQuiet:¬q∣G p (a+2)) (hAvoid:(G p (a+2)).Coprime T)
    (_hr:r.Prime) (hrPay:r∣G p (a+2)):
    r≠2∧r≠p∧r≠q∧r.Coprime T:=by
  have hr2:r≠2:=by
    intro he
    have hD:2∣G p (a+2):=he ▸ hrPay
    have h:=Nat.mod_eq_zero_of_dvd hD
    rw [G_mod_one (by decide :1<2) (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))] at h
    have hh:=Nat.odd_iff.mp hOdd
    omega
  have hrp:r≠p:=fun he=>own_not_dvd hp.one_lt (by omega) (he ▸ hrPay)
  have hrq:r≠q:=fun he=>hQuiet (he ▸ hrPay)
  exact ⟨hr2,hrp,hrq,hAvoid.coprime_dvd_left hrPay⟩

/-- A low-charge root cannot be harmless at q if the target is
unattained: each root must cause exactly the forbidden reverse phase.
In particular such roots are at least 2q−1. -/
theorem low_root_failure {p q a b T d r:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hGate:∀L,p∣G q L↔d∣L)
    (hB:¬d∣b+1) (hQuiet:¬q∣G p (a+2))
    (hT:0<T) (hTC:T.Coprime (p*q)) (hRatio:sig T*2=p*T)
    (hOdd:Odd (a+2)) (hAvoid:(G p (a+2)).Coprime T)
    (hNo:¬∃m:ℕ,0<m∧Den m=p^a*q^b)
    (hr:r.Prime) (hrPay:r∣G p (a+2)) (hLow:v p (r+1)≤1):
    (d∣b+v q (r+1)+1) ∧ q∣r+1 ∧ 2*q≤r+1:=by
  obtain ⟨hr2,hrp,hrq,hrT⟩:=eligible hp hq hp3 hOdd hQuiet hAvoid hr hrPay
  have hrC:=RootPairCoupon.root_coprime hp hq hr hrp hrq
  have hF:0<G p (a+2):=Gpos _ _ (by omega)
  have hPhase:d∣b+v q (r+1)+1:=by
    by_contra hn
    by_cases hz:v p (r+1)=0
    · have hrN:v p (sig r)=0:=by rwa [sigprime hr]
      obtain ⟨hRT,hRTC,hRP,hRQ,hRD⟩:=RootPairCoupon.neutral_amplify hp hq hpq hp3 hT hTC hRatio
        hr.pos hrC hrT hF hrPay hrN (RootPairCoupon.prime_even_sigma hr hr2)
      exact hNo (RootPairCoupon.close hp hq hpq ha hb hRT hRTC hRP hRD hGate hQuiet (by simpa [hRQ,sigprime hr] using hn))
    · have hU:v p (sig r)=1:=by rw [sigprime hr];omega
      have hD:=UniformNeutralShift.debt_of_paid hr.pos hF (dvd_mul_of_dvd_left hrPay (sig r))
      exact hNo (RootPairCoupon.close hp hq hpq ha hb hr.pos hrC hU hD hGate hQuiet (by simpa [sigprime hr] using hn))
  have hqD:q∣r+1:=by
    by_contra h
    have hz:v q (r+1)=0:=Nat.factorization_eq_zero_of_not_dvd h
    rw [hz,add_zero] at hPhase
    exact hB hPhase
  have hE:2∣r+1:=Nat.dvd_of_mod_eq_zero (by have hh:=Nat.odd_iff.mp (hr.odd_of_ne_two hr2);omega)
  have hC:(2:ℕ).Coprime q:=(Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  exact ⟨hPhase,hqD,Nat.le_of_dvd (Nat.succ_pos _) (hC.mul_dvd_of_dvd_of_dvd hE hqD)⟩

/-- A failure has either no p-neutral root, or a UNIQUE low-charge root.
Thus two low-charge roots with one neutral suffice even if BOTH collide
at q. All low-charge roots must be q-colliding. -/
theorem failure_profile {p q a b T d:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hGate:∀L,p∣G q L↔d∣L)
    (hB:¬d∣b+1) (hQuiet:¬q∣G p (a+2))
    (hT:0<T) (hTC:T.Coprime (p*q)) (hRatio:sig T*2=p*T)
    (hOdd:Odd (a+2)) (hAvoid:(G p (a+2)).Coprime T)
    (hNo:¬∃m:ℕ,0<m∧Den m=p^a*q^b):
    (∃r:ℕ,r.Prime∧r∣G p (a+2)∧v p (r+1)≤1)∧
    (∀ r:ℕ, r.Prime → (r∣G p (a+2)) → v p (r+1)≤1 → (d∣b+v q (r+1)+1) ∧ (q∣r+1) ∧ 2*q≤r+1)∧
    ∀r s:ℕ,r.Prime→s.Prime→(r∣G p (a+2))→(s∣G p (a+2))→
      (v p (r+1)=0) → (v p (s+1)≤1) → r=s:=by
  refine ⟨low_root hp (by omega) (by omega),?_,?_⟩
  · exact fun r hr hPay hLow=>low_root_failure hp hq hpq hp3 ha hb hGate hB hQuiet hT hTC hRatio hOdd hAvoid hNo hr hPay hLow
  · intro r s hr hs hrPay hsPay hrN hsL
    by_contra hrs
    obtain ⟨hr2,hrp,hrq,hrT⟩:=eligible hp hq hp3 hOdd hQuiet hAvoid hr hrPay
    obtain ⟨hs2,hsp,hsq,hsT⟩:=eligible hp hq hp3 hOdd hQuiet hAvoid hs hsPay
    by_cases hsN:v p (s+1)=0
    · exact hNo (RootPairCoupon.two_neutral_roots hp hq hpq hp3 ha hb hGate hB hQuiet hT hTC hRatio
        hr hs hrs hr2 hs2 hrp hsp hrq hsq hrT hsT hrPay hsPay hrN hsN)
    · have hsU:v p (s+1)=1:=by omega
      exact hNo (RootPairCoupon.neutral_and_unit hp hq hpq hp3 ha hb hGate hB hQuiet hT hTC hRatio
        hr hs hrs hr2 hrp hsp hrq hsq hrT hrPay hsPay hrN hsU)

/-- Failure forces every nontrivial divisor length l of the shifted row
to have geometric stock at least 2q−1. Unlike the old finite-period
roughness result, this is an explicit q-dependent threshold, with NO
upper bound on a,b and no size estimate on the amplifier. -/
theorem logarithmic_roughness {p q a b T d l:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hGate:∀L,p∣G q L↔d∣L)
    (hB:¬d∣b+1) (hQuiet:¬q∣G p (a+2))
    (hT:0<T) (hTC:T.Coprime (p*q)) (hRatio:sig T*2=p*T)
    (hOdd:Odd (a+2)) (hAvoid:(G p (a+2)).Coprime T)
    (hNo:¬∃m:ℕ,0<m∧Den m=p^a*q^b)
    (hl:2≤l) (hlD:l∣a+2):
    2*q≤G p l+1 ∧ 2*q≤p^l:=by
  obtain ⟨r,hr,hrD,hLow⟩:=low_root hp (by omega) hl
  have hFund:G p l∣G p (a+2):=by obtain ⟨k,hk⟩:=hlD;rw [hk];exact period_funding (dvd_refl _)
  have hR:=low_root_failure hp hq hpq hp3 ha hb hGate hB hQuiet hT hTC hRatio hOdd hAvoid hNo hr (hrD.trans hFund) hLow
  have hrle:=Nat.le_of_dvd (Gpos p l (by omega)) hrD
  have hGeom:=PairGateContraction.geom_lt hp.two_le l
  omega
#print axioms low_root
#print axioms low_root_failure
#print axioms failure_profile
#print axioms logarithmic_roughness
end RootPairObstruction
