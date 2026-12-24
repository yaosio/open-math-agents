import RevisitRankNeutral
import UniversalBinaryShift
namespace SourceFundedLift
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformPoweredDescendantSteering
set_option maxHeartbeats 9000000

/-- A single helper paid by the smaller target row can be used
without requiring that row to be quiet at the larger target.
Instead account for its full, possibly unbounded q-credit in
the q-exponent, and keep only the return q→p quiet. -/
theorem source_coupon {p q H d a b:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p<q) (ha:0<a) (hb:0<b) (hH:0<H) (hC:H.Coprime (p*q))
    (hPay:Den H∣G p d) (hLen:d∣a+v p (sig H)+1)
    (hQuiet:¬p∣G q (b+v q (G p (a+v p (sig H)+1))+v q (sig H)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let x:=a+v p (sig H)
  let y:=b+v q (G p (x+1))+v q (sig H)
  have hFund:G p d∣G p (x+1):=by
    obtain ⟨k,hk⟩:=hLen
    change x+1=d*k at hk
    rw [hk]
    exact period_funding (dvd_refl _)
  have hV:v p (G q (y+1))=0:=Nat.factorization_eq_zero_of_not_dvd hQuiet
  refine ⟨p^x*q^y*H,Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH,?_⟩
  apply (PairFundedModes.funded_ledger hp hq hpq ha hb hH hC).mpr
  exact ⟨by unfold x;omega,rfl,(hPay.trans hFund).trans (dvd_mul_right _ _)⟩

/-- For every odd prime p, one explicit dyadic coupon works
for every larger q. Its a-period depends only on p. Within
that a-progression, the only excluded b-phase for this coupon
is a single q→p return class, including the full p→q credit. -/
theorem universal_source_strip {p:ℕ} (hp:p.Prime) (hp3:3≤p):
    ∃D J:ℕ,0<D∧0<J∧D=2^(p-2)∧
      ∀ q : ℕ, q.Prime → p<q → ∃ r : ℕ, 2≤r∧
        ∀a b:ℕ,0<a→0<b→D∣a+J+1→
          ¬r∣b+v q (G p (a+J+1))+v q (G 2 (p-1))+1→
          ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let H:=2^(p-2)
  let D:=H
  let J:=v p (G 2 (p-1))
  have hH:0<H:=pow_pos (by decide) _
  have hSig:sig H=G 2 (p-1):=by unfold H;rw [gpow Nat.prime_two,show p-2+1=p-1 by omega]
  have hDvd:=natural_fermat hp (by decide :0<2)
    (fun h=>(not_le_of_gt (by omega :2<p)) (Nat.le_of_dvd (by decide :0<2) h))
  have hEq:=G_sub_one 2 (p-1) (by decide)
  simp only [Nat.reduceSubDiff,one_mul] at hEq
  have hP:p∣G 2 (p-1):=by simpa [hEq] using hDvd
  have hJ:0<J:=hp.factorization_pos_of_dvd (Gpos _ _ (by omega:0<p-1)).ne' hP
  have hFund:D∣G p D:=UniversalBinaryShift.dyadic_fund (hp.odd_of_ne_two (by omega)) (dvd_refl _)
  have hDH:Den H∣H:=by
    apply (Nat.factorization_le_iff_dvd (den_pos (U:=sig H) hH).ne' hH.ne').mp
    intro r
    change v r (Den H)≤v r H
    rw [den_v hH (sig_pos hH)]
    omega
  refine ⟨D,J,hH,hJ,rfl,?_⟩
  intro q hq hpq
  obtain ⟨r,hr,hReturn⟩:=OneCarrierWindow.exact_gate hq hp (ne_of_gt hpq)
  refine ⟨r,hr,?_⟩
  intro a b ha hb hLen hQuiet
  have hCP:(2:ℕ).Coprime p:=(Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hCQ:(2:ℕ).Coprime q:=(Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have hC:H.Coprime (p*q):=(hCP.mul_right hCQ).pow_left _
  apply source_coupon hp hq hpq ha hb hH hC (hDH.trans hFund)
  · rwa [hSig]
  · rw [hSig]
    exact fun h=>hQuiet ((hReturn _).mp h)

/-- The two-source choice principle: two coupons with the same
smaller-row length and different larger-row credit modulo
the q→p gate cover every positive b. The credits may include
the active p→q contribution. -/
theorem two_source_coupons {p q H K d a r:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p<q) (ha:0<a) (hH:0<H) (hK:0<K)
    (hCH:H.Coprime (p*q)) (hCK:K.Coprime (p*q))
    (hPH:v p (sig H)=v p (sig K))
    (hPayH:Den H∣G p d) (hPayK:Den K∣G p d)
    (hLen:d∣a+v p (sig H)+1)
    (hReturn:∀l:ℕ,p∣G q l↔r∣l)
    (hDiff:v q (sig H)%r≠v q (sig K)%r):
    ∀b:ℕ,0<b→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  intro b hb
  let x:=a+v p (sig H)+1
  let t:=v q (G p x)
  by_cases h:r∣b+t+v q (sig H)+1
  · have hNo:¬r∣b+t+v q (sig K)+1:=by
      intro h'
      have h1:(b+t+v q (sig H)+1)%r=0:=Nat.mod_eq_zero_of_dvd h
      have h2:(b+t+v q (sig K)+1)%r=0:=Nat.mod_eq_zero_of_dvd h'
      have hM:(b+t+1)+v q (sig H) ≡ (b+t+1)+v q (sig K) [MOD r]:=by
        unfold Nat.ModEq
        rw [show b+t+1+v q (sig H)=b+t+v q (sig H)+1 by ring,
            show b+t+1+v q (sig K)=b+t+v q (sig K)+1 by ring,h1,h2]
      exact hDiff (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hM)
    apply source_coupon hp hq hpq ha hb hK hCK hPayK
    · rwa [←hPH]
    · intro hh
      apply hNo
      unfold t x
      rw [hPH]
      exact (hReturn _).mp hh
  · exact source_coupon hp hq hpq ha hb hH hCH hPayH hLen (fun hh=>h ((hReturn _).mp hh))

#print axioms source_coupon
#print axioms universal_source_strip
#print axioms two_source_coupons
end SourceFundedLift
