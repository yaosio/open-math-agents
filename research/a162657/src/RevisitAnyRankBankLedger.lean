import RevisitTwoSourceCyclic
import OneCarrierNeutralExplicit
namespace RevisitAnyRankBankLedger
open A162657NeutralReceiverFibre Finset
set_option maxHeartbeats 14000000

/-- The exact collective bank ledger for arbitrary target rank.
The target set is positive-exponent support; every target has
exact net debit, and all off-target debts are fully paid.
No condition on funding direction, cycles, or bank support size. -/
theorem collective_ledger {P:Finset ℕ} (hP:PrimeSet P) (a e:ℕ→ℕ)
    (ha:∀p∈P,0<a p) {H:ℕ} (hH:0<H) (hHC:H.Coprime (BaseProd P)):
    Den (PowProd P e*H)=PowProd P a ↔
      (∀p∈P,e p=a p+v p (sig (PowProd P e))+v p (sig H))∧
      H∣sig (PowProd P e)*sig H:=by
  classical
  let N:=PowProd P e
  have hN:0<N:=pow_prod_pos hP e
  have hm:0<N*H:=Nat.mul_pos hN hH
  have hA:0<PowProd P a:=pow_prod_pos hP a
  have hSig:sig (N*H)=sig N*sig H:=sigmul (coprime_pow_prod_right hHC e).symm
  have hV (p:ℕ):v p (Den (N*H))=
      (if p∈P then e p else 0)+v p H-(v p (sig N)+v p (sig H)):=by
    rw [den_v hm (sig_pos hm),hSig,vmul hN hH,vmul (sig_pos hN) (sig_pos hH)]
    unfold N
    rw [powprod_v hP]
  have hPzero (p:ℕ) (hp:p∈P):v p H=0:=factorization_coprime_zero (hP p hp)
    ((Nat.coprime_prod_right_iff.mp hHC) p hp).symm
  change Den (N*H)=PowProd P a ↔ (∀p∈P,e p=a p+v p (sig N)+v p (sig H))∧H∣sig N*sig H
  constructor
  · intro hDen
    refine ⟨?_,?_⟩
    · intro p hp
      have hh:=hV p
      rw [hDen,powprod_v hP,if_pos hp,if_pos hp,hPzero p hp,add_zero] at hh
      have ha':0<a p:=ha p hp
      omega
    · apply (Nat.factorization_le_iff_dvd hH.ne' (Nat.mul_pos (sig_pos hN) (sig_pos hH)).ne').mp
      intro p
      change v p H≤v p (sig N*sig H)
      rw [vmul (sig_pos hN) (sig_pos hH)]
      by_cases hp:p∈P
      · rw [hPzero p hp];omega
      · have hh:=hV p
        rw [hDen,powprod_v hP,if_neg hp,if_neg hp,zero_add] at hh
        omega
  · rintro ⟨hEq,hPaid⟩
    apply Nat.eq_of_factorization_eq (den_pos hm).ne' hA.ne'
    intro p
    change v p (Den (N*H))=v p (PowProd P a)
    rw [hV,powprod_v hP]
    by_cases hp:p∈P
    · rw [if_pos hp,if_pos hp,hPzero p hp,add_zero]
      have hh:=hEq p hp
      omega
    · have hV':v p H≤v p (sig N*sig H):=(Nat.factorization_le_iff_dvd hH.ne' (Nat.mul_pos (sig_pos hN) (sig_pos hH)).ne').mpr hPaid p
      rw [vmul (sig_pos hN) (sig_pos hH)] at hV'
      rw [if_neg hp,if_neg hp,zero_add]
      omega

#print axioms collective_ledger
end RevisitAnyRankBankLedger
