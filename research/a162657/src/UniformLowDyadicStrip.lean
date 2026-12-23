import UniformOddLayerCount
namespace UniformLowDyadicStrip
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 10000000

theorem prime_three_mod_four_factor (n:ℕ) (hn:n%4=3):
    ∃ r:ℕ,r.Prime∧r%4=3∧r∣n:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    obtain ⟨r,hr,hd⟩:=Nat.exists_prime_and_dvd (by omega :n≠1)
    have hr2:r≠2:=by
      intro he
      subst r
      have hh:=Nat.mod_eq_zero_of_dvd hd
      omega
    have hrO:=Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
    rcases Nat.odd_mod_four_iff.mp hrO with h1|h3
    · obtain ⟨t,ht⟩:=hd
      have ht0:0<t:=by by_contra! h;rw [show t=0 by omega,mul_zero] at ht;omega
      have hlt:t<n:=by have hh:=Nat.mul_le_mul_right t hr.two_le;omega
      rw [ht,Nat.mul_mod,h1,one_mul,Nat.mod_mod] at hn
      obtain ⟨s,hs,hs3,hsD⟩:=ih t hlt hn
      exact ⟨s,hs,hs3,ht ▸ dvd_mul_of_dvd_right hsD r⟩
    · exact ⟨r,hr,h3,hd⟩

/-- Elementary Euclid proof of arbitrarily large primes 3 modulo four. -/
theorem prime_three_mod_four_gt (N:ℕ):
    ∃r:ℕ,N<r∧r.Prime∧r%4=3:=by
  let n:=4*N.factorial-1
  have hPos:0<N.factorial:=Nat.factorial_pos _
  have hn:n%4=3:=by unfold n;omega
  obtain ⟨r,hr,hr4,hD⟩:=prime_three_mod_four_factor n hn
  refine ⟨r,?_ ,hr,hr4⟩
  by_contra! hle
  have hFac:r∣N.factorial:=Nat.dvd_factorial hr.pos hle
  have hOne:=Nat.dvd_sub (dvd_mul_of_dvd_right hFac 4) hD
  have hE:4*N.factorial-n=1:=by unfold n;omega
  rw [hE] at hOne
  exact hr.not_dvd_one hOne

theorem donor_set (N k:ℕ):∃S:Finset ℕ,S.card=k∧∀r∈S,N<r∧r.Prime∧r%4=3:=by
  classical
  induction k with
  | zero=>exact ⟨∅,by simp,by simp⟩
  | succ k ih=>
    obtain ⟨S,hCard,hS⟩:=ih
    obtain ⟨r,hr,hrP,hr4⟩:=prime_three_mod_four_gt (max N (S.sup id))
    have hrS:r∉S:=fun h=> (not_le_of_gt hr) ((le_sup (f:=id) h).trans (le_max_right _ _))
    refine ⟨insert r S,by rw [card_insert_of_notMem hrS,hCard],?_⟩
    intro s hs
    rcases mem_insert.mp hs with rfl|hs
    · exact ⟨(le_max_left _ _).trans_lt hr,hrP,hr4⟩
    · exact hS s hs

def halfPeriod (r:ℕ):ℕ := r*((r-1)/2)
def period (S:Finset ℕ):ℕ := 2*(∏r∈S,halfPeriod r)

theorem half_odd {r:ℕ} (hr:r%4=3):Odd (halfPeriod r):=by
  have h1:Odd r:=Nat.odd_iff.mpr (by omega)
  have h2:Odd ((r-1)/2):=Nat.odd_iff.mpr (by omega)
  exact h1.mul h2

theorem odd_prod {S:Finset ℕ} (f:ℕ→ℕ) (h:∀r∈S,Odd (f r)):Odd (∏r∈S,f r):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp
  | insert r S hr ih=>
    rw [prod_insert hr]
    exact (h r (mem_insert_self _ _)).mul (ih (fun s hs=>h s (mem_insert_of_mem hs)))

theorem period_mod4 {S:Finset ℕ} (hS:∀r∈S,r%4=3):period S%4=2:=by
  have hO:=Nat.odd_iff.mp (odd_prod halfPeriod (fun r hr=>half_odd (hS r hr)))
  unfold period
  omega

theorem period_funds_each {S:Finset ℕ} {r:ℕ} (hr:r∈S) (h4:r%4=3):
    r*(r-1)∣period S:=by
  have hh:=dvd_prod_of_mem halfPeriod hr
  have hEq:r*(r-1)=2*halfPeriod r:=by
    unfold halfPeriod
    have hE:2*((r-1)/2)=r-1:=by omega
    calc
      _=r*(2*((r-1)/2)):=by rw [hE]
      _=_:=by ring
  rw [hEq]
  exact Nat.mul_dvd_mul_left 2 hh

/-- A p-dependent finite pool of source-neutral small primes 3 modulo
four yields a uniform low-dyadic source progression for ALL sufficiently
large q, regardless of q modulo four. The modulus has exactly one
factor of two, unlike the basic dyadic strip. -/
theorem all_large_source {p:ℕ} (hp:p.Prime) (hp3:3≤p):
    ∃Q M:ℕ,p<Q∧M%4=2∧∀q:ℕ,q.Prime→Q<q→
      ∃T:ℕ,(T=p-1∨T=(p-1)*p)∧∀a b:ℕ,0<a→0<b→
        M∣b+v q (G 2 T)+1→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  let budget:=(p-1)*p*p
  obtain ⟨S,hCard,hS⟩:=donor_set p budget
  let Q:=max (p+1) (S.sup id)
  let M:=period S
  refine ⟨Q,M,(by unfold Q;omega),period_mod4 (fun r hr=>(hS r hr).2.2),?_⟩
  intro q hq hqQ
  have hpq:p<q:=by unfold Q at hqQ;omega
  have hD:=natural_fermat hp (by decide :0<2)
    (fun h=>(not_le_of_gt (by omega :2<p)) (Nat.le_of_dvd (by decide :0<2) h))
  have hEq:=G_sub_one 2 (p-1) (by decide)
  simp only [Nat.reduceSubDiff,one_mul] at hEq
  have hP:p∣G 2 (p-1):=by simpa [hEq] using hD
  obtain ⟨T,hT,hT0,hPstep,hQstep⟩:=UniversalBinaryShift.adjacent_choice hp hq hpq hp3 (by omega :0<p-1) hP
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  refine ⟨T,hT,?_⟩
  intro a b ha hb hLayer
  let B:=b+v q (G 2 T)+1
  have hB:0<B:=by unfold B;omega
  have hTbound:T*p-1≤budget:=by
    unfold budget
    have hLe:T≤(p-1)*p:=by
      rcases hT with rfl|rfl
      · exact Nat.le_mul_of_pos_right _ hp.pos
      · exact le_rfl
    have hh:=Nat.mul_le_mul_right p hLe
    omega
  obtain ⟨R,hR,hRC,hR2,_,hPay,hQuiet,hRes⟩:=TernaryReserve.collect (M:=1) hp hq
    (Gpos q B hB) S (by
      intro r hr
      have h:=hS r hr
      have hrlt:r<q:=((le_sup (f:=id) hr).trans (le_max_right (p+1) _)).trans_lt hqQ
      have hrO:=Nat.odd_iff.mp (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three h.2.2))
      have hqO:=Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
      have hrq:r≠q:=ne_of_lt hrlt
      have hqr:q.Coprime r:=(Nat.coprime_primes hq h.2.1).mpr hrq.symm
      have hPer:r∣G q (r*(r-1)):=by
        have hh:=geom_return hqr
        simpa [Nat.totient_prime h.2.1,mul_comm] using hh
      have hRet:r*(r-1)∣B:=(period_funds_each hr h.2.2).trans hLayer
      obtain ⟨k,hk⟩:=hRet
      have hPaid:r∣G q B:=by rw [hk];exact period_funding hPer
      exact ⟨h.2.1,by omega,ne_of_gt h.1,hrq,h.2.1.not_dvd_one,hPaid,
        Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) (by omega)⟩)
  have hRes':2^(T*p-1)∣sig R:=(pow_dvd_pow 2 (by rw [hCard];exact hTbound)).trans hRes
  exact UniformNeutralShift.close hp hq hpq hp3 ha hb hg hGate hT0 hPstep hQstep hR hRC hR2 hPay hQuiet hRes'
#print axioms prime_three_mod_four_gt
#print axioms all_large_source
end UniformLowDyadicStrip
