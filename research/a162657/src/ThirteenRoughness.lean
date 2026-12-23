import ThirteenAmpData
namespace ThirteenRoughness
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open ThirteenAmpData
set_option maxHeartbeats 6000000
theorem sig1098 : sig 1098=2418 := by
    have h1 : sig 2=3 := sigprime (by decide : (2:ℕ).Prime)
    have h2 : sig (3^2)=13 := (gpow (by decide : (3:ℕ).Prime) 2).trans (by decide)
    have h3 : sig 61=62 := sigprime (by decide : (61:ℕ).Prime)
    have h4 : sig (2*3^2)=39 := (sigmul (by decide : (2:ℕ).Coprime (3^2))).trans (congrArg₂ (·*·) h1 h2)
    have h5 : sig (2*3^2*61)=2418 := (sigmul (by decide : (2*3^2:ℕ).Coprime 61)).trans (congrArg₂ (·*·) h4 h3)
    exact (congrArg sig (by decide : (2*3^2*61:ℕ)=1098).symm).trans h5

theorem large_cop {q:ℕ} (hq:q.Prime) (h:1093<q) : T.Coprime (13*q):=
  Tcop.mul_right (T_coprime_large hq h).symm

theorem length_restriction {q a b:ℕ} (hq:q.Prime) (h:1093<q) (ha:0<a) (hb:0<b)
    (hNo:¬∃m:ℕ,0<m∧Den m=13^a*q^b):
    Odd (a+v 13 (G q (b+1))+2) ∧ ¬3∣a+v 13 (G q (b+1))+2 :=by
  let L:=a+v 13 (G q (b+1))+2
  have hp:(13:ℕ).Prime:=by decide
  have hpq:13<q:=by omega
  have hQuiet:=GeneralCouponRoughness.shifted_quiet hp hq hpq hNo
  obtain ⟨hP,hQ⟩:=RootPairCoupon.amplifier_credit hp hq hpq (by decide) Tpos (large_cop hq h) T_ratio
  have hOdd:Odd L:=by
    by_contra hn
    have hE:L%2=0:=by have hx:=Nat.odd_iff.not.mp hn;omega
    have hD:Den T∣2:=UniformNeutralShift.debt_of_paid Tpos (by decide :0<2) (by rw [mul_comm 2 (sig T),T_ratio];exact dvd_mul_left T 13)
    have hG:2∣G 13 L:=Nat.dvd_of_mod_eq_zero (by rw [G_mod_one (by decide : 1<2) (by decide :13%2=1),hE])
    exact hNo (GeneralCouponRoughness.neutral_close hp hq hpq ha hb Tpos (large_cop hq h) hP hQ (hD.trans hG) hQuiet)
  refine ⟨hOdd,?_⟩
  intro h3
  have hC:q.Coprime 1098:=by
    rw [show (1098:ℕ)=2*3^2*61 by decide]
    exact (((Nat.coprime_primes hq (by decide : (2:ℕ).Prime)).mpr (by omega)).mul_right (((Nat.coprime_primes hq (by decide : (3:ℕ).Prime)).mpr (by omega)).pow_right 2)).mul_right ((Nat.coprime_primes hq (by decide : (61:ℕ).Prime)).mpr (by omega))
  have hH:(1098:ℕ).Coprime (13*q):=(by decide : (1098:ℕ).Coprime 13).mul_right hC.symm
  have hP':v 13 (sig 1098)=1:=by
    rw [sig1098,show (2418:ℕ)=13*186 by decide,v_mul (by decide :0<13) (by decide :0<186),show v 13 13=1 from hp.factorization_self,show v 13 186=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬13∣186)]
  have hQ':v q (sig 1098)=0:=by
    rw [sig1098,show (2418:ℕ)=2*3*13*31 by decide]
    apply Nat.factorization_eq_zero_of_not_dvd
    simp only [hq.dvd_mul]
    exact fun hh=>by rcases hh with ((hh|hh)|hh)|hh <;> exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hh
  have hPay:Den 1098∣183:=UniformNeutralShift.debt_of_paid (by decide :0<1098) (by decide :0<183) (by rw [sig1098];decide)
  have hG:183∣G 13 L:=by unfold L; obtain ⟨k,hk⟩:=h3;rw [hk];exact period_funding (by norm_num [G,Finset.sum_range_succ] :183∣G 13 3)
  exact hNo (GeneralCouponRoughness.neutral_close hp hq hpq ha hb (by decide :0<1098) hH hP' hQ' (hPay.trans hG) hQuiet)

theorem roughness {q a b l:ℕ} (hq:q.Prime) (h:1093<q) (ha:0<a) (hb:0<b)
    (hNo:¬∃m:ℕ,0<m∧Den m=13^a*q^b)
    (hl:2≤l) (hlD:l∣a+v 13 (G q (b+1))+2):
    2*q≤G 13 l+1∧2*q≤13^l:=by
  obtain ⟨hO,h3⟩:=length_restriction hq h ha hb hNo
  exact GeneralCouponRoughness.logarithmic_roughness (by decide : (13:ℕ).Prime) hq (by omega) (by decide)
    ha hb Tpos (large_cop hq h) T_ratio hO (avoid hO h3) hNo hl hlD
#print axioms length_restriction
#print axioms roughness
end ThirteenRoughness
