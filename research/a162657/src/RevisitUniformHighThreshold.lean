import RevisitBinaryCoupon
namespace RevisitUniformHighThreshold
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 16000000
theorem all_high_given_coupon {p q L r:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hL:0<L) (hr:r.Prime) (hrC:r.Coprime (p*q)) (hR2:r.Coprime 2)
    (hRp:v p (sig r)=1) (hRq:v q (sig r)=0) (hRF:r∣G 2 L) (hQuiet:¬q∣G 2 L):
    ∀a b D:ℕ,0<a→0<b→0<D→(q:ZMod p)^D=1→D*p^(r+(L-1))∣b+1→
      ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨e,he,hEGate,_⟩:=RevisitRankNeutral.exact_return hp hq hpq.ne
  have hRbound:r≤p^(r+1):=by
    have hA:r≤2^r:=r.lt_two_pow_self.le
    have hB:2^r≤p^r:=Nat.pow_le_pow_left (by omega) _
    exact hA.trans (hB.trans (Nat.pow_le_pow_right hp.pos (by omega)))
  let I:=r
  let E:=L-1
  intro a b D ha hb hD hAct hStock
  change D*p^(I+E)∣b+1 at hStock
  let _ : Fact q.Prime := ⟨hq⟩
  have hSign:(p:ZMod q)≠1∧(p:ZMod q)≠ -1:=by
    constructor
    · intro h
      have hh:p%q=1%q:=(ZMod.natCast_eq_natCast_iff p 1 q).mp (by simpa using h)
      rw [Nat.mod_eq_of_lt hpq,Nat.mod_eq_of_lt hq.one_lt] at hh
      omega
    · intro h
      have hh:((p+1:ℕ):ZMod q)=0:=by push_cast;rw [h];norm_num
      have hDiv:q∣p+1:=(ZMod.natCast_eq_zero_iff _ _).mp hh
      have hLt:p+1<q:=by
        have hpO:=Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        have hqO:=Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
        omega
      exact Nat.not_dvd_of_pos_of_lt (by omega) hLt hDiv
  have hF:0<G q (b+1):=Gpos _ _ (by omega)
  let M:=a+v p (G q (b+1))+v p (G 2 L)+1
  by_cases hBlock:q∣G p M
  · have hNot:¬q∣G p (M+1):=by
      intro h
      have h1: e∣M:=(hEGate _).mp hBlock
      have h2:e∣M+1:=(hEGate _).mp h
      have hh:=Nat.dvd_sub h2 h1
      rw [show M+1-M=1 by omega] at hh
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hh
    have hPay:r∣G q (b+1)*sig r*G 2 L:=dvd_mul_of_dvd_right hRF _
    have hBound:∀s:ℕ,s.Prime→s∣r→s≤p^(I+1):=by
      intro s hs h
      have hh:= (Nat.prime_dvd_prime_iff_eq hs hr).mp h
      simpa [hh,I] using hRbound
    exact RevisitLayerDescendants.universal_cyclic_bank hp hq hpq.ne hp3 (by omega) ha hb hD hL hAct hSign hStock
      hr.pos hrC hR2 hBound hPay hRq (by unfold E;omega) hQuiet (by
      rw [hRp]
      simpa [M,add_assoc,add_comm,add_left_comm] using hNot)
  · exact RevisitLayerDescendants.universal_cyclic_bank hp hq hpq.ne hp3 (by omega) ha hb hD hL hAct hSign hStock
      (H:=1) (by decide) (by simp) (by simp) (by intro s hs h;exact False.elim (hs.not_dvd_one h))
      (one_dvd _) (by simp [sig,v]) (by unfold E;omega) hQuiet (by simpa [sig,v,M] using hBlock)

theorem valuation_from_source {p q K:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hK:∀a b D:ℕ,0<a→0<b→0<D→(q:ZMod p)^D=1→D*p^K∣b+1→
      ∃m:ℕ,0<m∧Den m=p^a*q^b):
    ∀a b:ℕ,0<a→0<b→p∣G q (b+1)→K≤v p (b+1)→
      ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  intro a b ha hb hActive hVal
  have hDiv:p^K∣b+1:=(hp.pow_dvd_iff_le_factorization (by omega :b+1≠0)).mpr hVal
  obtain ⟨D,hD⟩:=hDiv
  have hD0:0<D:=by
    by_contra! h
    rw [show D=0 by omega,mul_zero] at hD
    omega
  have hPowDiv:p∣q^(b+1)-1:=by rw [←G_sub_one _ _ hq.one_lt.le];exact dvd_mul_of_dvd_right hActive _
  let _ : Fact p.Prime:=⟨hp⟩
  have hZ:((q^(b+1)-1:ℕ):ZMod p)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hPowDiv
  push_cast [Nat.cast_sub (Nat.one_le_pow _ _ hq.pos)] at hZ
  have hQ:(q:ZMod p)^(b+1)=1:=sub_eq_zero.mp hZ
  rw [hD,mul_comm,pow_mul] at hQ
  have hFrob (x:ZMod p) (j:ℕ):x^(p^j)=x:=by
    induction j with
    | zero=>simp
    | succ j ih=>rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  rw [hFrob] at hQ
  exact hK a b D ha hb hD0 hQ (by rw [hD,mul_comm])

#print axioms all_high_given_coupon
#print axioms valuation_from_source
end RevisitUniformHighThreshold

namespace RevisitUniformHighThreshold
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset

/-- The high-valuation threshold can depend only on the
smaller prime p, uniformly over ALL larger primes q. A fixed
coupon works for every q larger than its finite numerator
support; the finitely many smaller q have individual bounds. -/
theorem threshold_only_receiver {p:ℕ} (hp:p.Prime) (hp3:3≤p):
    ∃K:ℕ,∀q:ℕ,q.Prime→p<q→∀a b:ℕ,0<a→0<b→p∣G q (b+1)→K≤v p (b+1)→
      ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  obtain ⟨q0,hq0,hq0P⟩:=Nat.exists_infinite_primes (p+1)
  obtain ⟨L,r,hL,_,hr,hrq,_,hRp,_,hRF⟩:=RevisitBinaryCoupon.exists_coupon hp hq0P (by omega) (by omega) (B:=1) (by decide)
  let N:=max (r+1) (G 2 L)
  let S:=(range (N+1)).filter (fun q=>q.Prime∧p<q)
  have hEx (q:ℕ) (h:q∈S):∃K:ℕ,∀a b:ℕ,0<a→0<b→p∣G q (b+1)→K≤v p (b+1)→
      ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
    have hq: q.Prime∧p<q:=(mem_filter.mp h).2
    exact RevisitBinaryCoupon.high_valuation_reduction hp hq.1 hq.2 hp3
  let bound (q:ℕ):ℕ:=if h:q∈S then Classical.choose (hEx q h) else 0
  let K:=max (r+(L-1)) (S.sup bound)
  refine ⟨K,?_⟩
  intro q hq hpq a b ha hb hActive hV
  by_cases hSmall:q≤N
  · have hS:q∈S:=mem_filter.mpr ⟨mem_range.mpr (by omega),hq,hpq⟩
    have hBound:bound q≤K:=(le_sup (f:=bound) hS).trans (le_max_right _ _)
    have hh:Classical.choose (hEx q hS)≤v p (b+1):=by
      have hB:=hBound.trans hV
      simpa [bound,hS] using hB
    exact Classical.choose_spec (hEx q hS) a b ha hb hActive hh
  · have hrq':r<q:=by unfold N at hSmall;omega
    have hrq1:r+1<q:=by unfold N at hSmall;omega
    have hGq:G 2 L<q:=by unfold N at hSmall;omega
    have hRC:r.Coprime (p*q):=((Nat.coprime_primes hr hp).mpr (by omega)).mul_right
      ((Nat.coprime_primes hr hq).mpr hrq'.ne)
    have hR2:r.Coprime 2:=(Nat.coprime_primes hr Nat.prime_two).mpr (by omega)
    have hRq:v q (sig r)=0:=by
      rw [sigprime hr]
      exact Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) hrq1)
    have hQuiet:¬q∣G 2 L:=Nat.not_dvd_of_pos_of_lt (Gpos _ _ hL) hGq
    have hA:=all_high_given_coupon hp hq hpq hp3 hL hr hRC hR2 hRp hRq hRF hQuiet
    exact valuation_from_source hp hq hA a b ha hb hActive ((le_max_left _ _).trans hV)

#print axioms threshold_only_receiver
end RevisitUniformHighThreshold
