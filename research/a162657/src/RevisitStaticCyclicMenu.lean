import RevisitLayerDescendants
namespace RevisitStaticCyclicMenu
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 10000000

/-- Fully simultaneous paid binary/odd bank; no activated-layer
or acquisition-order requirement. -/
theorem cyclic_bank {p q a b L H:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hne:p≠q) (hp3:3≤p) (hq3:3≤q)
    (ha:0<a) (hb:0<b) (hL:0<L)
    (hH:0<H) (hHC:H.Coprime (p*q)) (hH2:H.Coprime 2)
    (hPay:H∣G q (b+1)*sig H*G 2 L) (hQuiet:v q (sig H)=0)
    (hBudget:L-1≤v 2 (G q (b+1))+v 2 (sig H))
    (hBinaryQuiet:¬q∣G 2 L)
    (hTargetQuiet:¬q∣G p (a+v p (G q (b+1))+v p (sig H)+v p (G 2 L)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let V:=2^(L-1)*H
  have hV:0<V:=Nat.mul_pos (pow_pos (by decide) _) hH
  have hVC:V.Coprime (p*q):=by
    have hc:(2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
    exact (hc.pow_left _).mul_left hHC
  have hSig:sig V=G 2 L*sig H:=by
    unfold V
    rw [sigmul (hH2.symm.pow_left _),gpow Nat.prime_two,show L-1+1=L by omega]
  have hF:0<G q (b+1):=Gpos _ _ (by omega)
  have hPaid:H∣G q (b+1)*sig V:=by
    rw [hSig,show G q (b+1)*(G 2 L*sig H)=G q (b+1)*sig H*G 2 L by ring]
    exact hPay
  have hBin:2^(L-1)∣G q (b+1)*sig V:=by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_pos hF (sig_pos hV)).ne').mpr
    change L-1≤v 2 (G q (b+1)*sig V)
    rw [hSig,v_mul hF (Nat.mul_pos (Gpos _ _ hL) (sig_pos hH)),v_mul (Gpos _ _ hL) (sig_pos hH)]
    omega
  have hPayV:V∣G q (b+1)*sig V:=(hH2.symm.pow_left _).mul_dvd_of_dvd_of_dvd hBin hPaid
  have hQ:v q (sig V)=0:=by
    rw [hSig,v_mul (Gpos _ _ hL) (sig_pos hH),hQuiet,show v q (G 2 L)=0 from Nat.factorization_eq_zero_of_not_dvd hBinaryQuiet]
  have hP:v p (sig V)=v p (sig H)+v p (G 2 L):=by
    rw [hSig,v_mul (Gpos _ _ hL) (sig_pos hH),add_comm]
  exact RevisitLayerDescendants.final_source_bank hp hq hne ha hb hV hVC hPayV hQ (by simpa [hP,add_assoc] using hTargetQuiet)

#print axioms cyclic_bank
end RevisitStaticCyclicMenu
