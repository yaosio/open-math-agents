import RevisitStaticCyclicMenu
import ResidualPoweredCoupon
namespace RevisitTwoSourceCyclic
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 12000000

/-- Exact simultaneous valuation ledger at two powered target rows.
Arbitrary powered odd helpers may be financed by either row,
the binary numerator, or one another. No order restrictions.
Binary stock is a scalar budget after splitting coprime odd part. -/
theorem cyclic_two_source_iff {p q a b x y L H:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hL:0<L) (hH:0<H) (hHC:H.Coprime (p*q)) (hH2:H.Coprime 2):
    let F:=G p (x+1)*G q (y+1)
    Den (p^x*q^y*(2^(L-1)*H))=p^a*q^b ↔
      x=a+v p (G q (y+1))+v p (G 2 L)+v p (sig H) ∧
      y=b+v q (G p (x+1))+v q (G 2 L)+v q (sig H) ∧
      H∣F*G 2 L*sig H ∧ L-1≤v 2 F+v 2 (sig H):=by
  dsimp
  let F:=G p (x+1)*G q (y+1)
  let V:=2^(L-1)*H
  have hV:0<V:=Nat.mul_pos (pow_pos (by decide) _) hH
  have hF:0<F:=Nat.mul_pos (Gpos _ _ (by omega)) (Gpos _ _ (by omega))
  have hVC:V.Coprime (p*q):=by
    have hc:(2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
    exact (hc.pow_left _).mul_left hHC
  have hSig:sig V=G 2 L*sig H:=by
    unfold V
    rw [sigmul (hH2.symm.pow_left _),gpow Nat.prime_two,show L-1+1=L by omega]
  have hOwn:v 2 (G 2 L)=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd (by decide) hL)
  change Den (p^x*q^y*V)=p^a*q^b ↔
      x=a+v p (G q (y+1))+v p (G 2 L)+v p (sig H) ∧
      y=b+v q (G p (x+1))+v q (G 2 L)+v q (sig H) ∧
      H∣F*G 2 L*sig H ∧ L-1≤v 2 F+v 2 (sig H)
  rw [PairFundedModes.funded_ledger hp hq hpq ha hb hV hVC,hSig,v_mul (Gpos _ _ hL) (sig_pos hH),v_mul (Gpos _ _ hL) (sig_pos hH)]
  rw [show a+v p (G q (y+1))+(v p (G 2 L)+v p (sig H))=a+v p (G q (y+1))+v p (G 2 L)+v p (sig H) by ring,
      show b+v q (G p (x+1))+(v q (G 2 L)+v q (sig H))=b+v q (G p (x+1))+v q (G 2 L)+v q (sig H) by ring]
  change (_ ∧ _ ∧ Den V∣F) ↔ (_ ∧ _ ∧ H∣F*G 2 L*sig H ∧ L-1≤v 2 F+v 2 (sig H))
  rw [ResidualPoweredCoupon.paid_iff hV hF,hSig]
  constructor
  · rintro ⟨hx,hy,hPay⟩
    have h1:H∣F*(G 2 L*sig H):=(dvd_mul_left H (2^(L-1))).trans hPay
    have h2:2^(L-1)∣F*(G 2 L*sig H):=(dvd_mul_right (2^(L-1)) H).trans hPay
    have hVal:L-1≤v 2 (F*(G 2 L*sig H)):=(Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.mul_pos hF (Nat.mul_pos (Gpos _ _ hL) (sig_pos hH))).ne').mp h2
    rw [v_mul hF (Nat.mul_pos (Gpos _ _ hL) (sig_pos hH)),v_mul (Gpos _ _ hL) (sig_pos hH),hOwn,zero_add] at hVal
    exact ⟨hx,hy,by simpa [mul_assoc] using h1,hVal⟩
  · rintro ⟨hx,hy,hPay,hBudget⟩
    have h2:2^(L-1)∣F*(G 2 L*sig H):=by
      apply (Nat.prime_two.pow_dvd_iff_le_factorization
        (Nat.mul_pos hF (Nat.mul_pos (Gpos _ _ hL) (sig_pos hH))).ne').mpr
      change L-1≤v 2 (F*(G 2 L*sig H))
      rw [v_mul hF (Nat.mul_pos (Gpos _ _ hL) (sig_pos hH)),v_mul (Gpos _ _ hL) (sig_pos hH),hOwn,zero_add]
      exact hBudget
    exact ⟨hx,hy,(hH2.symm.pow_left _).mul_dvd_of_dvd_of_dvd h2 (by simpa [mul_assoc] using hPay)⟩

#print axioms cyclic_two_source_iff
end RevisitTwoSourceCyclic
