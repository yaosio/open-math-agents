import ThirteenRoughness
namespace StockParity
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 5000000

theorem stock_one {p q a b:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (hNo:¬∃m:ℕ,0<m∧Den m=p^a*q^b):
    ((G p (a+v p (G q (b+1))+2):ℕ):ZMod q)=1:=by
  let x:=a+v p (G q (b+1))
  have hActive:q∣G p (x+1):=by
    by_contra h
    have hZero:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd h
    have hD:=ShallowPairBox.ledger_to_den (p:=p) (q:=q) (a:=a) (b:=b) (x:=x) (y:=b)
      hp hq (ne_of_lt hpq) rfl (by omega)
    exact hNo ⟨p^x*q^b,Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _),hD⟩
  change ((G p (x+2):ℕ):ZMod q)=1
  rw [show x+2=1+(x+1) by omega,Gadd]
  push_cast
  rw [show ((G p (x+1):ℕ):ZMod q)=0 from (ZMod.natCast_eq_zero_iff _ _).mpr hActive]
  simp [G]

/-- A low-charge prime-power stock with odd multiplicity cannot be
the obstruction. No factorization or exponent cutoff is assumed. -/
theorem prime_power_even {p q a b T r e:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p) (ha:0<a) (hb:0<b)
    (hT:0<T) (hTC:T.Coprime (p*q)) (hRatio:sig T*2=p*T)
    (hOdd:Odd (a+v p (G q (b+1))+2))
    (hAvoid:(G p (a+v p (G q (b+1))+2)).Coprime T)
    (hNo:¬∃m:ℕ,0<m∧Den m=p^a*q^b) (hr:r.Prime)
    (hPow:G p (a+v p (G q (b+1))+2)=r^e):Even e:=by
  obtain ⟨s,hs,hsD,hsLow⟩:=RootPairObstruction.low_root hp (by omega) (show 2≤a+v p (G q (b+1))+2 by omega)
  rw [hPow] at hsD
  have heq:s=r:=(Nat.prime_dvd_prime_iff_eq hs hr).mp (hs.dvd_of_dvd_pow hsD)
  subst s
  have hR:r∣G p (a+v p (G q (b+1))+2):=by rwa [hPow]
  have hColl:= (GeneralCouponRoughness.low_root_collision hp hq hpq hp3 ha hb hT hTC hRatio hOdd hAvoid hNo hr hR hsLow).1
  have hZ:((r:ℕ):ZMod q)=-1:=by
    have hz:((r+1:ℕ):ZMod q)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hColl
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  by_contra hn
  have ho:Odd e:=Nat.not_even_iff_odd.mp hn
  have hF:=stock_one hp hq hpq hNo
  rw [hPow] at hF
  push_cast at hF
  rw [hZ,ho.neg_one_pow] at hF
  have h2:((2:ℕ):ZMod q)=0:=by push_cast;linear_combination -hF
  exact (Nat.not_dvd_of_pos_of_lt (by decide :0<2) (by omega)) ((ZMod.natCast_eq_zero_iff _ _).mp h2)

theorem thirteen_prime_power_even {q a b r e:ℕ} (hq:q.Prime) (h:1093<q)
    (ha:0<a) (hb:0<b) (hNo:¬∃m:ℕ,0<m∧Den m=13^a*q^b)
    (hr:r.Prime) (hPow:G 13 (a+v 13 (G q (b+1))+2)=r^e):Even e:=by
  obtain ⟨hO,h3⟩:=ThirteenRoughness.length_restriction hq h ha hb hNo
  exact prime_power_even (by decide : (13:ℕ).Prime) hq (by omega) (by decide) ha hb
    ThirteenAmpData.Tpos (ThirteenRoughness.large_cop hq h) ThirteenAmpData.T_ratio hO (ThirteenAmpData.avoid hO h3) hNo hr hPow
/-- If every prime factor of the shifted stock is low-charge,
a missing target forces an even total prime multiplicity. -/
theorem all_low_even {p q a b T:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p) (ha:0<a) (hb:0<b)
    (hT:0<T) (hTC:T.Coprime (p*q)) (hRatio:sig T*2=p*T)
    (hOdd:Odd (a+v p (G q (b+1))+2))
    (hAvoid:(G p (a+v p (G q (b+1))+2)).Coprime T)
    (hNo:¬∃m:ℕ,0<m∧Den m=p^a*q^b)
    (hLow:∀ r:ℕ, r.Prime → (r∣G p (a+v p (G q (b+1))+2)) → v p (r+1)≤1):
    Even (∑ r∈(G p (a+v p (G q (b+1))+2)).primeFactors,
      (G p (a+v p (G q (b+1))+2)).factorization r):=by
  classical
  let F:=G p (a+v p (G q (b+1))+2)
  have hF:0<F:=Gpos _ _ (by omega)
  have hCast:∀r∈F.primeFactors,(r:ZMod q)=-1:=by
    intro r hr
    obtain ⟨hrP,hrD,_⟩:=Nat.mem_primeFactors.mp hr
    have hColl: q∣r+1:=(GeneralCouponRoughness.low_root_collision hp hq hpq hp3 ha hb hT hTC hRatio hOdd hAvoid hNo hrP hrD (hLow r hrP hrD)).1
    have hz:((r+1:ℕ):ZMod q)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hColl
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  change Even (∑r∈F.primeFactors,F.factorization r)
  by_contra hn
  have ho:=Nat.not_even_iff_odd.mp hn
  have hS: (F:ZMod q)=1:=stock_one hp hq hpq hNo
  have hFac:=Nat.prod_primeFactors_pow_factorization hF.ne'
  have hpw:(F:ZMod q)=(-1)^(∑r∈F.primeFactors,F.factorization r):=by
    conv_lhs => rw [hFac]
    push_cast
    rw [←Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun r hr=>congrArg (fun z:ZMod q=>z^(F.factorization r)) (hCast r hr))
  rw [ho.neg_one_pow,hS] at hpw
  have h2:((2:ℕ):ZMod q)=0:=by push_cast;linear_combination hpw
  exact (Nat.not_dvd_of_pos_of_lt (by decide :0<2) (by omega)) ((ZMod.natCast_eq_zero_iff _ _).mp h2)
#print axioms all_low_even
#print axioms stock_one
#print axioms prime_power_even
#print axioms thirteen_prime_power_even
end StockParity
