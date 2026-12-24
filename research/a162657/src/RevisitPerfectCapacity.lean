import RevisitRowReplacement
import UniversalBinaryShift
namespace RevisitPerfectCapacity
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 12000000

/-- A maximum-stock one-defect odd square, missing a
Mersenne-prime companion r=2^(a+1)−1, cannot have any present
row with capacity at least 2^a units of its lock. Otherwise
jump to length 2^a*g, obtaining the binary stock for the
perfect block, insert it, then undo the row jump scaled by
2. This increases stock without restoring the cleared
odd target. -/
theorem no_perfect_replacement {n M W p t u L R g a r K:ℕ}
    (hn:0<n) (h:Reach n M W) (ht:t.Prime) (ht2:t≠2) (hT:v t W=0)
    (hOdd:Odd M) (hSquare:∃X:ℕ,M=X^2)
    (hu:u.Prime) (huM:u∣M) (hL:0<L) (hR:0<R) (hC:u.Coprime R)
    (hm:M=u^(L-1)*R) (hg:0<g) (hgL:g∣L)
    (hGate:∀j:ℕ,G u L∣W*G u j↔g∣j)
    (ha:0<a) (hr:r.Prime) (hMer:r=G 2 (a+1)) (hMissing:¬r∣M)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W)
    (hK:0<K) (hGK:g∣K) (hFund:2^a∣G u K):
    L+v u W<K:=by
  obtain ⟨hM,hW,_,_,_⟩:=invariant hn h
  by_contra! hCap
  obtain ⟨V,hEq⟩:=(RevisitRowInterval.length_interval hu hL hK hW hgL hGate).mpr ⟨hGK,hCap⟩
  have hV:0<V:=by
    by_contra! h
    have he:V=0:=by omega
    rw [he,zero_mul,zero_mul] at hEq
    have hh:0<W*u^L*G u K:=Nat.mul_pos (Nat.mul_pos hW (pow_pos hu.pos _)) (Gpos _ _ hK)
    omega
  have hReach:=RevisitRowReplacement.replace_length hu hL hK hW hV hR hC (hm ▸ h) hEq
  let N:=u^(K-1)*R
  have hN:0<N:=Nat.mul_pos (pow_pos hu.pos _) hR
  have hUodd:Odd u:=by
    apply hu.odd_of_ne_two
    intro he
    subst u
    have hh:=Nat.odd_iff.mp hOdd
    omega
  have hu2:u≠2:=by
    intro he
    subst u
    have hh:=Nat.odd_iff.mp hOdd
    omega
  have hUnot2:(2:ℕ).Coprime u:=(Nat.coprime_primes Nat.prime_two hu).mpr hu2.symm
  have hNo2:¬2∣M:=by have hh:=Nat.odd_iff.mp hOdd;omega
  have h2R:(2:ℕ).Coprime R:=by
    have h2M: (2:ℕ).Coprime M:=(Nat.prime_two.coprime_iff_not_dvd).mpr hNo2
    exact h2M.of_dvd_right (hm ▸ dvd_mul_left _ _)
  have h2N:(2:ℕ).Coprime N:=(hUnot2.pow_right _).mul_right h2R
  have hRC:r.Coprime M:=(hr.coprime_iff_not_dvd).mpr hMissing
  have hRU:r.Coprime u:=hRC.of_dvd_right huM
  have hRR:r.Coprime R:=hRC.of_dvd_right (hm ▸ dvd_mul_left _ _)
  have hRN:r.Coprime N:=(hRU.pow_right _).mul_right hRR
  have hVU:v u M=L-1:=by
    have hVR:v u R=0:=factorization_coprime_zero hu hC
    rw [hm,v_mul (pow_pos hu.pos _) hR,v_qpow hu,hVR];simp
  have hEven:=RevisitParityCatalyst.square_v (p:=u) hM hSquare
  rw [hVU] at hEven
  have hLodd:Odd L:=by
    have hh:=Nat.even_iff.mp hEven
    exact Nat.odd_iff.mpr (by omega)
  have hGodd:¬2∣G u L:=by
    intro hh
    have hMod:=Nat.mod_eq_zero_of_dvd hh
    rw [G_mod_one (by decide) (Nat.odd_iff.mp hUodd)] at hMod
    have hh:=Nat.odd_iff.mp hLodd
    omega
  have hGcop:(2:ℕ).Coprime (G u L):=(Nat.prime_two.coprime_iff_not_dvd).mpr hGodd
  have hD:2^a∣V*u^K*G u L:=by
    rw [←hEq]
    exact dvd_mul_of_dvd_right hFund _
  have hCp:((2:ℕ)^a).Coprime (u^K*G u L):=
    ((hUnot2.pow_right _).mul_right hGcop).pow_left _
  have hPay:2^a∣V:=hCp.dvd_of_dvd_mul_right (by simpa [mul_assoc] using hD)
  have hSeed:=RevisitPerfectSwap.insert_perfect hn hReach ha hr hMer h2N hRN hPay
  let H:=2^a*r
  have hHP:u.Coprime H:=((hUnot2.symm).pow_right _).mul_right hRU.symm
  have hHR:0<R*H:=Nat.mul_pos hR (Nat.mul_pos (pow_pos (by decide) _) hr.pos)
  have hHRC:u.Coprime (R*H):=hC.mul_right hHP
  have hSeed':Reach n (u^(K-1)*(R*H)) (2*V):=by
    have he:N*2^a*r=u^(K-1)*(R*H):=by unfold N H;ring
    rwa [he] at hSeed
  have hEq':(2*V)*u^K*G u L=(2*W)*u^L*G u K:=by
    calc
      _=2*(V*u^K*G u L):=by ring
      _=2*(W*u^L*G u K):=by rw [hEq]
      _=_:=by ring
  have hNew:=RevisitRowReplacement.replace_length hu hK hL (Nat.mul_pos (by decide) hV)
    (Nat.mul_pos (by decide) hW) hHR hHRC hSeed' hEq'
  have hForm:u^(L-1)*(R*H)=M*H:=by rw [hm];ring
  rw [hForm] at hNew
  have h2V:v t 2=0:=Nat.factorization_eq_zero_of_not_dvd (by
    intro hD
    exact ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp hD))
  have hZero:v t (2*W)=0:=by rw [v_mul (by decide:0<(2:ℕ)) hW,h2V,hT,zero_add]
  have hBound:=hMax _ _ hNew (Or.inr hZero)
  omega

theorem perfect_capacity_bound {n M W p t u L R g a r:ℕ}
    (hn:0<n) (h:Reach n M W) (ht:t.Prime) (ht2:t≠2) (hT:v t W=0)
    (hOdd:Odd M) (hSquare:∃X:ℕ,M=X^2)
    (hu:u.Prime) (huM:u∣M) (hL:0<L) (hR:0<R) (hC:u.Coprime R)
    (hm:M=u^(L-1)*R) (hg:0<g) (hgL:g∣L)
    (hGate:∀j:ℕ,G u L∣W*G u j↔g∣j)
    (ha:0<a) (hr:r.Prime) (hMer:r=G 2 (a+1)) (hMissing:¬r∣M)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    L+v u W<2^a*g:=by
  have hUodd:Odd u:=by
    apply hu.odd_of_ne_two
    intro he
    subst u
    have hh:=Nat.odd_iff.mp hOdd
    omega
  exact no_perfect_replacement hn h ht ht2 hT hOdd hSquare hu huM hL hR hC hm hg hgL hGate ha hr hMer hMissing hMax
    (Nat.mul_pos (pow_pos (by decide) _) hg) (dvd_mul_left _ _)
    (UniversalBinaryShift.dyadic_fund hUodd (dvd_mul_right _ _))

/-- A stronger local rigidity criterion: in an odd-square
maximal core, if some missing perfect companion would be
funded by any even length of a present row (2^a | u+1), then
that entire row is isolated: g=L and stock<g. -/
theorem rigid_when_successor_funds {n M W p t u L R g a r:ℕ}
    (hn:0<n) (h:Reach n M W) (ht:t.Prime) (ht2:t≠2) (hT:v t W=0)
    (hOdd:Odd M) (hSquare:∃X:ℕ,M=X^2)
    (hu:u.Prime) (huM:u∣M) (hL:0<L) (hR:0<R) (hC:u.Coprime R)
    (hm:M=u^(L-1)*R) (hg:0<g) (hgL:g∣L)
    (hGate:∀j:ℕ,G u L∣W*G u j↔g∣j)
    (ha:0<a) (hr:r.Prime) (hMer:r=G 2 (a+1)) (hMissing:¬r∣M)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W)
    (hUF:2^a∣u+1):
    g=L∧v u W<g:=by
  have hG:G u 2=u+1:=by simp [G,Finset.sum_range_succ,add_comm]
  have hDiv:G u 2∣G u (2*g):=period_funding (dvd_refl _)
  have hPay:2^a∣G u (2*g):=(show 2^a∣G u 2 by rw [hG];exact hUF).trans hDiv
  have hBound:=no_perfect_replacement hn h ht ht2 hT hOdd hSquare hu huM hL hR hC hm hg hgL hGate ha hr hMer hMissing hMax
    (by omega:0<2*g) (dvd_mul_left g 2) hPay
  obtain ⟨k,hk⟩:=hgL
  have hk0:0<k:=by
    by_contra! h
    have he:k=0:=by omega
    rw [he,mul_zero] at hk
    omega
  have hk1:k=1:=by
    by_contra! h
    have hk2:2≤k:=by omega
    have hLe:2*g≤L:=by rw [hk,mul_comm];exact Nat.mul_le_mul_left _ hk2
    omega
  rw [hk1,mul_one] at hk
  exact ⟨hk.symm,by omega⟩

#print axioms no_perfect_replacement
#print axioms perfect_capacity_bound
#print axioms rigid_when_successor_funds
end RevisitPerfectCapacity
