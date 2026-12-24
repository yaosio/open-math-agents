import SourceFundedLift
import RevisitLockRemainder
namespace QuantitativeSourceTower
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformPoweredDescendantSteering UniformOddTowerSize
set_option maxHeartbeats 12000000

theorem gate_bound {p q d:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hd:0<d) (hGate:∀L:ℕ,q∣G p L↔d∣L):
    d≤q:=by
  let A:=G p d
  let Z:=A/q
  have hA:0<A:=Gpos _ _ hd
  have hQ:q∣A:=(hGate d).mpr (dvd_refl _)
  have hAZ:Z*q=A:=Nat.div_mul_cancel hQ
  have hZD:Z∣A:=Nat.div_dvd_of_dvd hQ
  have hZ:0<Z:=Nat.pos_of_dvd_of_pos hZD hA
  have hGcd:A.gcd Z=Z:=Nat.gcd_eq_right_iff_dvd.mpr hZD
  have hRem:A/A.gcd Z=q:=by rw [hGcd,←hAZ,Nat.mul_div_cancel_left _ hZ]
  have hLock:∀j:ℕ,G p d∣Z*G p j↔d∣j:=by
    intro j
    rw [RevisitLockRemainder.reduce_lock hA,hRem]
    exact hGate j
  exact (RevisitLockRemainder.period_le_remainder hp hd hd hLock).trans_eq hRem

/-- If a binary helper has p-credit J not divisible by the
p→q return gate D, then by scaling the source length and
choosing one of two q-adic phases, obtain every b along one
explicit progression in a. The period is polynomial in q
once the binary length T (at most p(p−1)) is fixed. -/
theorem all_b_progression {p q T D r:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p<q) (hp3:3≤p) (hT:0<T) (hD:2≤D) (hr:2≤r)
    (hFor:∀L:ℕ,q∣G p L↔D∣L) (hBack:∀L:ℕ,p∣G q L↔r∣L)
    (hCredit:¬D∣v p (G 2 T)):
    ∃a0 P:ℕ,0<a0∧0<P∧P≤(v p (G 2 T)+2)*2^(T-1)*D*q^2∧
      ∀k b:ℕ,0<b→∃m:ℕ,0<m∧Den m=p^(a0+P*k)*q^b:=by
  let H:=2^(T-1)
  let J:=v p (G 2 T)
  let K:=v q (G 2 T)
  let F:=(J+2)*H*D
  have hH:0<H:=pow_pos (by decide) _
  have hF:0<F:=Nat.mul_pos (Nat.mul_pos (by omega) hH) (by omega)
  have hFJ:J+2≤F:=by
    unfold F
    exact (Nat.le_mul_of_pos_right _ hH).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hDF:D∣F:=dvd_mul_left _ _
  have hHF:H∣F:=(dvd_mul_left H (J+2)).trans (dvd_mul_right _ D)
  have hSig:sig H=G 2 T:=by unfold H;rw [gpow Nat.prime_two,show T-1+1=T by omega]
  have h2C:(2:ℕ).Coprime (p*q):=((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_right ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega))
  have hHC:H.Coprime (p*q):=h2C.pow_left _
  have hDH:Den H∣H:=by
    apply (Nat.factorization_le_iff_dvd (den_pos (U:=sig H) hH).ne' hH.ne').mp
    intro t
    change v t (Den H)≤v t H
    rw [den_v hH (sig_pos hH)]
    omega
  have hQ:= (hFor D).mpr (dvd_refl D)
  have hCarry:=carry_active hq (by omega:q≠2) hp.one_lt (by omega:0<D) hF hQ hDF
  have hDFq:D∣F*q:=hDF.trans (dvd_mul_right _ _)
  have hFqPos:0<F*q:=Nat.mul_pos hF hq.pos
  have hCarryq:=carry_active hq (by omega:q≠2) hp.one_lt (by omega:0<D) hFqPos hQ hDFq
  have hDiv:(F*q)/D=(F/D)*q:=by
    obtain ⟨u,hu⟩:=hDF
    rw [hu,mul_assoc,Nat.mul_div_cancel_left _ (by omega:0<D),Nat.mul_div_cancel_left _ (by omega:0<D)]
  rw [hDiv,v_mul (Nat.div_pos (Nat.le_of_dvd hF hDF) (by omega)) hq.pos,show v q q=1 from hq.factorization_self] at hCarryq
  have hDiff:v q (G p (F*q))=v q (G p F)+1:=by omega
  have hChoice:∃L:ℕ,(L=F∨L=F*q)∧¬r∣v q (G p L)+K:=by
    by_cases h:r∣v q (G p F)+K
    · refine ⟨F*q,Or.inr rfl,?_⟩
      intro hh
      rw [hDiff] at hh
      have hd:=Nat.dvd_sub hh h
      have he:v q (G p F)+1+K-(v q (G p F)+K)=1:=by omega
      rw [he] at hd
      exact (Nat.not_dvd_of_pos_of_lt (by decide:0<(1:ℕ)) (by omega)) hd
    · exact ⟨F,Or.inl rfl,h⟩
  obtain ⟨L,hLF,hQuiet⟩:=hChoice
  have hFL:F∣L:=by rcases hLF with rfl|rfl;exact dvd_refl _;exact dvd_mul_right _ _
  have hL:0<L:=by rcases hLF with rfl|rfl;exact hF;exact hFqPos
  have hLJ:J+2≤L:=hFJ.trans (Nat.le_of_dvd hL hFL)
  have hDL:D∣L:=hDF.trans hFL
  have hHL:H∣L:=hHF.trans hFL
  have hLcap:L≤F*q:=by rcases hLF with rfl|rfl;exact Nat.le_mul_of_pos_right _ hq.pos;exact le_rfl
  let a0:=L-J-1
  let P:=q*L
  refine ⟨a0,P,by unfold a0;omega,Nat.mul_pos hq.pos hL,?_,?_⟩
  · unfold P
    calc
      _≤q*(F*q):=Nat.mul_le_mul_left q hLcap
      _=(J+2)*2^(T-1)*D*q^2:=by unfold F H;ring
  intro k b hb
  let a:=a0+P*k
  let L':=L*(1+q*k)
  have ha:0<a:=by unfold a a0;omega
  have hLen:a+J+1=L':=by
    unfold a a0 P L'
    have haEq:L-J-1+J+1=L:=by omega
    calc
      _=(L-J-1+J+1)+q*L*k:=by ring
      _=L*(1+q*k):=by rw [haEq];ring
  have hDL':D∣L':=hDL.trans (dvd_mul_right _ _)
  have hHL':H∣L':=hHL.trans (dvd_mul_right _ _)
  have hL':0<L':=Nat.mul_pos hL (by omega)
  have hK0:v q (1+q*k)=0:=Nat.factorization_eq_zero_of_not_dvd (by
    intro h
    have hh:=Nat.dvd_sub h (dvd_mul_right q k)
    have h1:q∣1:=by simpa using hh
    exact hq.not_dvd_one h1)
  have hVal:v q (G p L')=v q (G p L):=by
    have hC1:=carry_active hq (by omega:q≠2) hp.one_lt (by omega:0<D) hL' hQ hDL'
    have hC0:=carry_active hq (by omega:q≠2) hp.one_lt (by omega:0<D) hL hQ hDL
    have hDiv':L'/D=L/D*(1+q*k):=by
      obtain ⟨u,hu⟩:=hDL
      unfold L'
      rw [hu,mul_assoc,Nat.mul_div_cancel_left _ (by omega:0<D),Nat.mul_div_cancel_left _ (by omega:0<D)]
    rw [hDiv',v_mul (Nat.div_pos (Nat.le_of_dvd hL hDL) (by omega)) (by omega),hK0,add_zero] at hC1
    omega
  by_cases h:r∣b+1
  · have hNo:¬r∣b+v q (G p L')+K+1:=by
      intro h'
      rw [hVal] at h'
      have hh:=Nat.dvd_sub h' h
      have he:b+v q (G p L)+K+1-(b+1)=v q (G p L)+K:=by omega
      rw [he] at hh;exact hQuiet hh
    have hFund:Den H∣G p L':=hDH.trans (UniversalBinaryShift.dyadic_fund (hp.odd_of_ne_two (by omega)) hHL')
    have hFund':Den H∣G p (a+v p (sig H)+1):=by rw [hSig,hLen];exact hFund
    have hNo':¬p∣G q (b+v q (G p (a+v p (sig H)+1))+v q (sig H)+1):=by
      rw [hSig,hLen,hBack]
      exact hNo
    exact SourceFundedLift.source_coupon hp hq hpq ha hb hH hHC hFund' (dvd_refl _) hNo'
  · have hQuietQ:¬D∣a+1:=by
      intro hD'
      have hh:=Nat.dvd_sub hDL' hD'
      have he:L'-(a+1)=J:=by omega
      rw [he] at hh
      exact hCredit hh
    have hVQ:v q (G p (a+1))=0:=Nat.factorization_eq_zero_of_not_dvd (fun hh=>hQuietQ ((hFor _).mp hh))
    have hVP:v p (G q (b+1))=0:=Nat.factorization_eq_zero_of_not_dvd (fun hh=>h ((hBack _).mp hh))
    exact ⟨p^a*q^b,Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _),
      ShallowPairBox.ledger_to_den hp hq (ne_of_lt hpq) (by omega) (by omega)⟩

/-- Quantitative uniform tower in the larger target exponent.
For every odd p<q, an explicit arithmetic progression in a
has every positive b attained. The a-period is bounded by
(T+2)·2^(T−1)·q³ with T∈{p−1,p(p−1)}. This is substantially
smaller than the general arbitrary-rank carrier construction
and polynomial in the larger prime. -/
theorem all_pairs_quantitative {p q:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p<q) (hp3:3≤p):
    ∃T a0 P:ℕ,(T=p-1∨T=(p-1)*p)∧0<a0∧0<P∧P≤(T+2)*2^(T-1)*q^3∧
      ∀k b:ℕ,0<b→∃m:ℕ,0<m∧Den m=p^(a0+P*k)*q^b:=by
  obtain ⟨D,hD,hFor⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  obtain ⟨r,hr,hBack⟩:=OneCarrierWindow.exact_gate hq hp (ne_of_gt hpq)
  have hDvd:=natural_fermat hp (by decide :0<2)
    (fun h=>(not_le_of_gt (by omega :2<p)) (Nat.le_of_dvd (by decide :0<2) h))
  have hEq:=G_sub_one 2 (p-1) (by decide)
  simp only [Nat.reduceSubDiff,one_mul] at hEq
  have hP:p∣G 2 (p-1):=by simpa [hEq] using hDvd
  have hT0:0<p-1:=by omega
  have hStep:=UniversalBinaryShift.p_step hp hp3 hT0 hP
  have hChoice:∃T:ℕ,(T=p-1∨T=(p-1)*p)∧0<T∧¬D∣v p (G 2 T):=by
    by_cases h:D∣v p (G 2 (p-1))
    · refine ⟨(p-1)*p,Or.inr rfl,Nat.mul_pos hT0 hp.pos,?_⟩
      intro hh
      rw [hStep] at hh
      have hd:=Nat.dvd_sub hh h
      have hOne:D∣1:=by simpa using hd
      exact (Nat.not_dvd_of_pos_of_lt (by decide:0<(1:ℕ)) (by omega)) hOne
    · exact ⟨p-1,Or.inl rfl,hT0,h⟩
  obtain ⟨T,hT,hTpos,hCredit⟩:=hChoice
  obtain ⟨a0,P,ha,hPpos,hBound,hAll⟩:=
    all_b_progression hp hq hpq hp3 hTpos hD hr hFor hBack hCredit
  have hDq:D≤q:=gate_bound hp hq (by omega) hFor
  have hGpos:=Gpos 2 T hTpos
  have hJpow:p^(v p (G 2 T))∣G 2 T:=(hp.pow_dvd_iff_le_factorization hGpos.ne').mpr le_rfl
  have hJle:(2:ℕ)^(v p (G 2 T))≤G 2 T:=
    (Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd hGpos hJpow)
  have hGt:G 2 T<2^T:=by
    have hh:=G_sub_one 2 T (by decide)
    simp only [Nat.reduceSubDiff,one_mul] at hh
    have hpw:0<(2:ℕ)^T:=pow_pos (by decide) _
    omega
  have hJ:v p (G 2 T)<T:=by
    by_contra! h
    have hh:(2:ℕ)^T≤2^(v p (G 2 T)):=Nat.pow_le_pow_right (by decide) h
    omega
  refine ⟨T,a0,P,hT,ha,hPpos,?_ ,hAll⟩
  calc
    _≤(v p (G 2 T)+2)*2^(T-1)*D*q^2:=hBound
    _≤(T+2)*2^(T-1)*q*q^2:=Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hDq)
    _=(T+2)*2^(T-1)*q^3:=by ring

#print axioms gate_bound
#print axioms all_b_progression
#print axioms all_pairs_quantitative
end QuantitativeSourceTower
