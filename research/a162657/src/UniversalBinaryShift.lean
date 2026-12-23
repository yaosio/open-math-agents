import VariableShiftPigeonhole
import OneCarrierWindow
namespace UniversalBinaryShift
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 7000000

theorem p_step {p L:ℕ} (hp:p.Prime) (hp3:3≤p) (hL:0<L) (hP:p∣G 2 L):
    v p (G 2 (L*p))=v p (G 2 L)+1:=by
  have h:=UniformOddTowerSize.carry_active hp (by omega) (by decide :1<(2:ℕ)) hL
    (Nat.mul_pos hL hp.pos) hP (dvd_mul_right L p)
  rwa [Nat.mul_div_cancel_left _ hL,show v p p=1 from hp.factorization_self] at h

theorem q_step {p q L:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hL:0<L) (hQ:q∣G 2 L):
    v q (G 2 (L*p))=v q (G 2 L):=by
  have h:=UniformOddTowerSize.carry_active hq (by omega) (by decide :1<(2:ℕ)) hL
    (Nat.mul_pos hL hp.pos) hQ (dvd_mul_right L p)
  rw [Nat.mul_div_cancel_left _ hL] at h
  have hz:v q p=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hp.pos hpq)
  rwa [hz,add_zero] at h

/-- Among L,Lp,Lp², two adjacent lengths always have the same
q-credit and consecutive p-credits. No condition p∤q−1. -/
theorem adjacent_choice {p q L:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hL:0<L) (hP:p∣G 2 L):
    ∃T:ℕ,(T=L∨T=L*p) ∧ 0<T ∧
    v p (G 2 (T*p))=v p (G 2 T)+1 ∧ v q (G 2 (T*p))=v q (G 2 T):=by
  by_cases hQ:q∣G 2 L
  · exact ⟨L,Or.inl rfl,hL,p_step hp hp3 hL hP,q_step hp hq hpq hp3 hL hQ⟩
  by_cases hQ':q∣G 2 (L*p)
  · have hLp:=Nat.mul_pos hL hp.pos
    exact ⟨L*p,Or.inr rfl,hLp,p_step hp hp3 hLp (period_funding hP),q_step hp hq hpq hp3 hLp hQ'⟩
  · have h1:v q (G 2 L)=0:=Nat.factorization_eq_zero_of_not_dvd hQ
    have h2:v q (G 2 (L*p))=0:=Nat.factorization_eq_zero_of_not_dvd hQ'
    exact ⟨L,Or.inl rfl,hL,p_step hp hp3 hL hP,by omega⟩

/-- The elementary dyadic funding identity retained from BinarySharedShift. -/
theorem dyadic_fund {q A E:ℕ} (hq:Odd q) (h:2^E∣A):2^E∣G q A:=by
  have hPow:∀ k:ℕ,2^k∣G q (2^k):=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [pow_succ,G_times]
      have hG:G (q^(2^k)) 2=q^(2^k)+1:=by simp [G,Finset.sum_range_succ,add_comm]
      have hEven:2∣G (q^(2^k)) 2:=by
        rw [hG]
        have hh:=Nat.odd_iff.mp (hq.pow (n:=2^k))
        exact Nat.dvd_of_mod_eq_zero (by omega)
      exact Nat.mul_dvd_mul ih hEven
  obtain ⟨k,hk⟩:=h
  rw [hk]
  exact (hPow E).trans (period_funding (dvd_refl _))

/-- Uniform dyadic source strip: starting with any binary return L
for p, the required modulus exponent is at most L*p²−1, independently
of q (as opposed to an lcm with q−1). -/
theorem uniform_dyadic_strip {p q L g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hL:0<L) (hP:p∣G 2 L) (hg:2≤g)
    (hGate:∀l,q∣G p l↔g∣l):
    ∃T:ℕ,(T=L∨T=L*p) ∧ ∀a b:ℕ,0<a→0<b→
      2^(T*p-1)∣b+v q (G 2 T)+1→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨T,hT,hT0,hPstep,hQstep⟩:=adjacent_choice hp hq hpq hp3 hL hP
  refine ⟨T,hT,?_⟩
  intro a b ha hb hFund
  let j:=v p (G 2 T)
  let k:=v q (G 2 T)
  let u:=v p (G q (b+k+1))
  have hChoice:∃S:ℕ,(S=T∨S=T*p) ∧ v q (G 2 S)=k ∧ ¬g∣a+u+v p (G 2 S)+1:=by
    by_cases h:g∣a+u+j+1
    · refine ⟨T*p,Or.inr rfl,hQstep,?_⟩
      rw [hPstep]
      intro h'
      have hh:=Nat.dvd_sub h' h
      have heq:a+u+(v p (G 2 T)+1)+1-(a+u+j+1)=1:=by unfold j;omega
      rw [heq] at hh
      exact (Nat.not_dvd_of_pos_of_lt (by decide :0<1) (by omega)) hh
    · exact ⟨T,Or.inl rfl,rfl,h⟩
  obtain ⟨S,hS,hK,hQuiet⟩:=hChoice
  have hS0:0<S:=by rcases hS with rfl|rfl;exact hT0;exact Nat.mul_pos hT0 hp.pos
  have hST:S≤T*p:=by rcases hS with rfl|rfl;exact Nat.le_mul_of_pos_right _ hp.pos;exact le_rfl
  let H:=2^(S-1)
  let x:=a+u+v p (G 2 S)
  let y:=b+k
  have hH:0<H:=pow_pos (by decide) _
  have hHS:sig H=G 2 S:=by unfold H;rw [gpow Nat.prime_two,show S-1+1=S by omega]
  have h2C:(2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
  have hHC:H.Coprime (p*q):=h2C.pow_left _
  have hDebt:H∣G q (y+1):=by
    have hD:H∣2^(T*p-1):=pow_dvd_pow 2 (by omega)
    exact hD.trans (dyadic_fund (hq.odd_of_ne_two (by omega)) hFund)
  have hDH:Den H∣H:=by
    apply (Nat.factorization_le_iff_dvd (den_pos (U:=sig H) hH).ne' hH.ne').mp
    intro r
    change v r (Den H)≤v r H
    rw [den_v hH (sig_pos hH)]
    omega
  have hQzero:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd (fun hh=>hQuiet ((hGate _).mp hh))
  have hm:0<p^x*q^y*H:=Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH
  refine ⟨p^x*q^y*H,hm,(PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr ⟨?_,?_,?_⟩⟩
  · rw [hHS]
  · rw [hHS,hK,hQzero,add_zero]
  · exact (hDH.trans hDebt).trans (dvd_mul_left _ _)
/-- Every odd pair has a uniform receiver strip whose modulus is
bounded solely by the smaller prime p, not by q. -/
theorem all_odd_pairs {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p):
    ∃T:ℕ,(T=p-1∨T=(p-1)*p) ∧ ∀a b:ℕ,0<a→0<b→
      2^(T*p-1)∣b+v q (G 2 T)+1→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hD:=natural_fermat hp (by decide :0<2)
    (fun h=>(not_le_of_gt (by omega :2<p)) (Nat.le_of_dvd (by decide :0<2) h))
  have hEq:=G_sub_one 2 (p-1) (by decide)
  simp only [Nat.reduceSubDiff,one_mul] at hEq
  have hP:p∣G 2 (p-1):=by simpa [hEq] using hD
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  exact uniform_dyadic_strip hp hq hpq hp3 (by omega :0<p-1) hP hg hGate

#print axioms adjacent_choice
#print axioms uniform_dyadic_strip

#print axioms all_odd_pairs
end UniversalBinaryShift
