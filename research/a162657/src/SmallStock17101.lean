import ShortPoweredMenu
namespace SmallStock17101
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open UniformPoweredDescendantSteering FourCycle17101
set_option maxHeartbeats 9000000
theorem pr31:(31:ℕ).Prime:=by decide

theorem strip {H d:ℕ} (hH:0<H) (hC:H.Coprime (17*101))
    (hD:Den H∣G 101 d) (hP:v 17 (sig H)=1) (hQ:v 101 (sig H)=0):
    ∀a b:ℕ,0<a→0<b→d∣b+1→∃m:ℕ,0<m∧Den m=17^a*101^b:=by
  intro a b ha hb hPeriod
  have hFund:Den H∣G 101 (b+1):=hD.trans (by obtain ⟨k,hk⟩:=hPeriod;rw [hk];exact period_funding (dvd_refl _))
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate pr_17 pr_101 (by decide :17≠101)
  have hSig1:sig 1=1:=by simp [sig]
  have hVQ:v 101 (sig 1)=0:=by rw [hSig1];simp [v]
  have hVP:v 17 (sig 1)=0:=by rw [hSig1];simp [v]
  have hDiff:v 17 (sig 1)%g≠v 17 (sig H)%g:=by
    rw [hVP,hP,Nat.zero_mod,Nat.mod_eq_of_lt (by omega :1<g)]
    decide
  have hPay:Den 1∣G 101 (b+v 101 (sig 1)+1):=(ResidualPoweredCoupon.paid_iff (by decide :0<(1:ℕ)) (Gpos _ _ (by omega))).mpr (one_dvd _)
  exact UniformPoweredDescendantSteering.two_modes pr_17 pr_101 (by decide) ha hb hg hGate
    (by decide :0<(1:ℕ)) hH (Nat.coprime_one_left _) hC (hVQ.trans hQ.symm) hDiff hPay (by rw [hVQ,add_zero];exact hFund)

def H4:ℕ:=2^7*3^2*5*7*13
theorem sig4:sig H4=2227680:=by
  unfold H4
  rw [sigmul (by decide : (2^7*3^2*5*7:ℕ).Coprime (13)),
    sigmul (by decide : (2^7*3^2*5:ℕ).Coprime (7)),
    sigmul (by decide : (2^7*3^2:ℕ).Coprime (5)),
    sigmul (by decide : (2^7:ℕ).Coprime (3^2)),
    gpow Nat.prime_two,
    gpow pr_3,
    sigprime pr_5,
    sigprime (by decide : (7:ℕ).Prime),
    sigprime pr_13]
  decide
theorem family4:∀a b:ℕ,0<a→0<b→4∣b+1→∃m:ℕ,0<m∧Den m=17^a*101^b:=by
  apply strip (H:=H4) (d:=4) (by decide) (by decide)
  · apply (ResidualPoweredCoupon.paid_iff (by decide :0<H4) (Gpos _ _ (by decide :0<(4:ℕ)))).mpr
    have hG:G 101 4=1040604:=by apply Nat.eq_of_mul_eq_mul_left (by decide :0<101-1);exact (G_sub_one 101 4 (by decide)).trans (by norm_num)
    rw [hG,sig4]
    decide
  · rw [sig4,show (2227680:ℕ)=17*131040 by decide,v_mul (by decide :0<17) (by decide :0<131040),show v 17 17=1 from pr_17.factorization_self,show v 17 131040=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
  · rw [sig4];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬101∣2227680)
#print axioms family4

def H5:ℕ:=2^7*3*5^2*31
theorem sig5:sig H5=1011840:=by
  unfold H5
  rw [sigmul (by decide : (2^7*3*5^2:ℕ).Coprime (31)),
    sigmul (by decide : (2^7*3:ℕ).Coprime (5^2)),
    sigmul (by decide : (2^7:ℕ).Coprime (3)),
    gpow Nat.prime_two,
    sigprime pr_3,
    gpow pr_5,
    sigprime pr31]
  decide
theorem family5:∀a b:ℕ,0<a→0<b→5∣b+1→∃m:ℕ,0<m∧Den m=17^a*101^b:=by
  apply strip (H:=H5) (d:=5) (by decide) (by decide)
  · apply (ResidualPoweredCoupon.paid_iff (by decide :0<H5) (Gpos _ _ (by decide :0<(5:ℕ)))).mpr
    have hG:G 101 5=105101005:=by apply Nat.eq_of_mul_eq_mul_left (by decide :0<101-1);exact (G_sub_one 101 5 (by decide)).trans (by norm_num)
    rw [hG,sig5]
    decide
  · rw [sig5,show (1011840:ℕ)=17*59520 by decide,v_mul (by decide :0<17) (by decide :0<59520),show v 17 17=1 from pr_17.factorization_self,show v 17 59520=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
  · rw [sig5];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬101∣1011840)
#print axioms family5

def H6:ℕ:=2^7*3^3*5^2*31
theorem sig6:sig H6=10118400:=by
  unfold H6
  rw [sigmul (by decide : (2^7*3^3*5^2:ℕ).Coprime (31)),
    sigmul (by decide : (2^7*3^3:ℕ).Coprime (5^2)),
    sigmul (by decide : (2^7:ℕ).Coprime (3^3)),
    gpow Nat.prime_two,
    gpow pr_3,
    gpow pr_5,
    sigprime pr31]
  decide
theorem family6:∀a b:ℕ,0<a→0<b→6∣b+1→∃m:ℕ,0<m∧Den m=17^a*101^b:=by
  apply strip (H:=H6) (d:=6) (by decide) (by decide)
  · apply (ResidualPoweredCoupon.paid_iff (by decide :0<H6) (Gpos _ _ (by decide :0<(6:ℕ)))).mpr
    have hG:G 101 6=10615201506:=by apply Nat.eq_of_mul_eq_mul_left (by decide :0<101-1);exact (G_sub_one 101 6 (by decide)).trans (by norm_num)
    rw [hG,sig6]
    decide
  · rw [sig6,show (10118400:ℕ)=17*595200 by decide,v_mul (by decide :0<17) (by decide :0<595200),show v 17 17=1 from pr_17.factorization_self,show v 17 595200=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
  · rw [sig6];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬101∣10118400)
#print axioms family6

/-- Three inexpensive source periods cover all receiver exponents;
for instance every b≡3 mod 4 is now attained by this uniform bank. -/
theorem three_strips (a b:ℕ) (ha:0<a) (hb:0<b)
    (h:4∣b+1∨5∣b+1∨6∣b+1):∃m:ℕ,0<m∧Den m=17^a*101^b:=by
  rcases h with h|h|h
  · exact family4 a b ha hb h
  · exact family5 a b ha hb h
  · exact family6 a b ha hb h
#print axioms three_strips
end SmallStock17101
