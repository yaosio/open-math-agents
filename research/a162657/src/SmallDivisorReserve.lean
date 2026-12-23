import BinarySelfReserve
namespace SmallDivisorReserve
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 7000000

/-- A missing target with a binary unit row cannot have E distinct
small odd prime divisors of its adjusted shifted length.
No fixed p/2 amplifier, no restriction on p mod 4, and arbitrary
initial reverse carry. The smallness condition excludes q-collisions;
a low-charge root at each length either solves directly or adds a
p- and q-neutral binary coupon. -/
theorem small_prime_reserve {p q a b E:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b)
    (hBP:v p (G 2 (E+1))=1) (hBQ:v q (G 2 (E+1))=0)
    (I:Finset ℕ) (hCount:E≤I.card)
    (hI:∀l∈I,l.Prime∧l≠2∧l∣a+v p (G q (b+1))+2∧p^l<2*q):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  by_contra hNo
  let L:=a+v p (G q (b+1))+2
  let F:=G p L
  have hF:0<F:=Gpos _ _ (by omega)
  have hQuiet:¬q∣F:=GeneralCouponRoughness.shifted_quiet hp hq hpq hNo
  have ex(l:ℕ)(hl:l∈I):∃r:ℕ,r.Prime∧r∣G p l∧v p (r+1)≤1:=
    RootPairObstruction.low_root hp (by omega) (hI l hl).1.two_le
  let r:=fun l:ℕ=>if hl:l∈I then Classical.choose (ex l hl) else 0
  have hr(l:ℕ)(hl:l∈I):(r l).Prime∧r l∣G p l∧v p (r l+1)≤1:=by
    unfold r
    rw [dif_pos hl]
    exact Classical.choose_spec (ex l hl)
  have hFund(l:ℕ)(hl:l∈I):r l∣F:=by
    obtain ⟨k,hk⟩:=(hI l hl).2.2.1
    unfold F L
    rw [hk]
    exact (hr l hl).2.1.trans (period_funding (dvd_refl _))
  have hElig(l:ℕ)(hl:l∈I):r l≠2∧r l≠p∧r l≠q:=by
    have h2:r l≠2:=by
      intro he
      have hd:2∣G p l:=he ▸ (hr l hl).2.1
      have hm:=Nat.mod_eq_zero_of_dvd hd
      rw [G_mod_one (by decide :1<2) (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))] at hm
      have ho:=Nat.odd_iff.mp ((hI l hl).1.odd_of_ne_two (hI l hl).2.1)
      omega
    have hp':r l≠p:=fun he=>own_not_dvd hp.one_lt (by have h:= (hI l hl).1.pos;omega) (he ▸ (hr l hl).2.1)
    have hq':r l≠q:=fun he=>hQuiet (he ▸ (hFund l hl))
    exact ⟨h2,hp',hq'⟩
  have hQ(l:ℕ)(hl:l∈I):¬q∣r l+1:=by
    intro hh
    have hR2:2∣r l+1:=by
      have ho:=Nat.odd_iff.mp ((hr l hl).1.odd_of_ne_two (hElig l hl).1)
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hCQ:(2:ℕ).Coprime q:=(Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
    have hBound:=Nat.le_of_dvd (Nat.succ_pos (r l)) (hCQ.mul_dvd_of_dvd_of_dvd hR2 hh)
    have hRoot:=Nat.le_of_dvd (Gpos p l (hI l hl).1.pos) (hr l hl).2.1
    have hGeom:=PairGateContraction.geom_lt hp.two_le l
    have hSmall: p^l<2*q:=(hI l hl).2.2.2
    omega
  have hP(l:ℕ)(hl:l∈I):¬p∣r l+1:=by
    intro h
    have hRP:=hr l hl
    have hV:1≤v p (r l+1):=by
      exact (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp (by simpa using h)
    have hV':v p (sig (r l))=1:=by rw [sigprime hRP.1];omega
    have hVQ:v q (sig (r l))=0:=by rw [sigprime hRP.1];exact Nat.factorization_eq_zero_of_not_dvd (hQ l hl)
    have hD:=UniformNeutralShift.debt_of_paid hRP.1.pos hF (dvd_mul_of_dvd_left (hFund l hl) (sig (r l)))
    exact hNo (GeneralCouponRoughness.neutral_close hp hq hpq ha hb hRP.1.pos
      (RootPairCoupon.root_coprime hp hq hRP.1 (hElig l hl).2.1 (hElig l hl).2.2) hV' hVQ hD hQuiet)
  have hInj:Set.InjOn r I:=by
    intro i hi j hj heq
    obtain ⟨d,hd,hGate⟩:=OneCarrierWindow.exact_gate hp (hr i hi).1 (hElig i hi).2.1.symm
    have hiD:d∣i:=(hGate _).mp (hr i hi).2.1
    have hjD:d∣j:=(hGate _).mp (heq.symm ▸ (hr j hj).2.1)
    have hiP: i.Prime:=(hI i hi).1
    have hjP: j.Prime:=(hI j hj).1
    have hiE:d=i:=(hiP.eq_one_or_self_of_dvd d hiD).resolve_left (by omega)
    have hjE:d=j:=(hjP.eq_one_or_self_of_dvd d hjD).resolve_left (by omega)
    omega
  let V:=I.image r
  have hVCard:V.card=I.card:=card_image_of_injOn hInj
  have hV(l:ℕ)(hl:l∈V):l.Prime∧l≠2∧l≠p∧l≠q∧l∣F∧¬p∣l+1:=by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hl
    exact ⟨(hr i hi).1,(hElig i hi).1,(hElig i hi).2.1,(hElig i hi).2.2,hFund i hi,hP i hi⟩
  let R:=∏r∈V,r
  obtain ⟨hR,hRC,hR2,hRP,hRN,hRB⟩:=BinarySelfReserve.bank hp hq hF V hV
  have hSig:sig R=∏r∈V,(r+1):=by
    unfold R
    rw [ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
    · exact Finset.prod_congr rfl (fun r hr=>sigprime (hV r hr).1)
    · intro i hi j hj hne
      exact (Nat.coprime_primes (hV i hi).1 (hV j hj).1).mpr hne
  have hRQ:v q (sig R)=0:=by
    rw [hSig]
    unfold v
    rw [Nat.factorization_prod_apply (fun r _=>Nat.succ_ne_zero r)]
    apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hs
    exact Nat.factorization_eq_zero_of_not_dvd (hQ i hi)
  obtain ⟨hH,hHC,hHP,hHQ,hHD⟩:=BinarySelfReserve.amplify hp hq hpq hp3 hR hRC hR2 hF hRP hRN
    ((pow_dvd_pow 2 (show E≤V.card by omega)).trans hRB) hBP hBQ
  exact hNo (GeneralCouponRoughness.neutral_close hp hq hpq ha hb hH hHC hHP (hHQ.trans hRQ) hHD hQuiet)
#print axioms small_prime_reserve
end SmallDivisorReserve
