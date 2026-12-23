import DirichletLowDyadicPair
namespace ShiftedCommonReserve
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 10000000
/-- A common source-shifting reserve can supply both adjacent binary
rows even if it charges the receiver p arbitrarily. It needs only
one actual source length, not an lcm of target prime returns. -/
theorem close {p q a b T g R:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hT:0<T) (hPstep:v p (G 2 (T*p))=v p (G 2 T)+1)
    (hQstep:v q (G 2 (T*p))=v q (G 2 T))
    (hR:0<R) (hRC:R.Coprime (p*q)) (hR2:R.Coprime 2)
    (hPay:R∣G q (b+v q (G 2 T)+v q (sig R)+1))
    (hRes:2^(T*p-1)∣sig R):∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let j:=v p (G 2 T)
  let k:=v q (G 2 T)
  let t:=v q (sig R)
  let u:=v p (G q (b+k+t+1))
  let J:=v p (sig R)
  have hChoice:∃S:ℕ,(S=T∨S=T*p)∧v q (G 2 S)=k∧¬g∣a+u+J+v p (G 2 S)+1:=by
    by_cases h:g∣a+u+J+j+1
    · refine ⟨T*p,Or.inr rfl,hQstep,?_⟩
      rw [hPstep]
      intro h'
      have hh:=Nat.dvd_sub h' h
      have heq:a+u+J+(v p (G 2 T)+1)+1-(a+u+J+j+1)=1:=by unfold j;omega
      rw [heq] at hh
      exact (Nat.not_dvd_of_pos_of_lt (by decide :0<1) (by omega)) hh
    · exact ⟨T,Or.inl rfl,rfl,h⟩
  obtain ⟨S,hS,hK,hNo⟩:=hChoice
  have hS0:0<S:=by rcases hS with rfl|rfl;exact hT;exact Nat.mul_pos hT hp.pos
  have hST:S≤T*p:=by rcases hS with rfl|rfl;exact Nat.le_mul_of_pos_right _ hp.pos;exact le_rfl
  let H:=2^(S-1)*R
  let x:=a+u+J+v p (G 2 S)
  let y:=b+k+t
  have hH:0<H:=Nat.mul_pos (pow_pos (by decide) _) hR
  have hSig:sig H=G 2 S*sig R:=by
    unfold H
    rw [sigmul (hR2.symm.pow_left _),gpow Nat.prime_two,show S-1+1=S by omega]
  have hHC:H.Coprime (p*q):=by
    have h2:(2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right
      ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
    exact (h2.pow_left _).mul_left hRC
  have hF:0<G q (y+1):=Gpos _ _ (by omega)
  have hPaid:H∣G q (y+1)*sig R:=by
    have hBin:2^(S-1)∣sig R:=(pow_dvd_pow 2 (by omega)).trans hRes
    have hh:=Nat.mul_dvd_mul hBin hPay
    simpa [H,y,k,t,mul_comm] using hh
  have hPaid':H∣G q (y+1)*sig H:=by
    rw [hSig]
    exact hPaid.trans (by
      have hh:G q (y+1)*sig R∣G 2 S*(G q (y+1)*sig R):=dvd_mul_left _ _
      rw [show G q (y+1)*(G 2 S * sig R)=G 2 S*(G q (y+1)*sig R) by ring];exact hh)
  have hDebt:=UniformNeutralShift.debt_of_paid hH hF hPaid'
  have hVq:v q (sig H)=k+t:=by
    rw [hSig,v_mul (Gpos _ _ hS0) (sig_pos hR),hK]
  have hVp:v p (sig H)=v p (G 2 S)+J:=by rw [hSig,v_mul (Gpos _ _ hS0) (sig_pos hR)]
  have hQzero:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd (fun hh=>hNo ((hGate _).mp hh))
  have hm:0<p^x*q^y*H:=Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH
  refine ⟨p^x*q^y*H,hm,(PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr ⟨?_,?_,?_⟩⟩
  · rw [hVp];unfold x u y;ring
  · rw [hVq,hQzero,add_zero]
    unfold y
    ring
  · exact hDebt.trans (dvd_mul_left _ _)

#print axioms close
end ShiftedCommonReserve
