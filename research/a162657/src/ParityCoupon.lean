import ShiftedCommonReserve
namespace ParityCoupon
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 10000000

/-- A paid prime coupon may add exactly one q-credit without increasing
the binary exponent. Dirichlet's residue 4q−1 mod 4q² forces this and
gives r=3 mod 4, allowing a low-dyadic funding period. -/
theorem one_coupon {q N:ℕ} (hq:q.Prime) (hq3:3≤q):
    ∃r:ℕ,N<r∧r.Prime∧r%4=3∧v q (r+1)=1:=by
  let a:=4*q-1
  have h2:a.Coprime 2:=(Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h;have hh:=Nat.mod_eq_zero_of_dvd h;unfold a at hh;omega)).symm
  have h4:a.Coprime 4:=by simpa using h2.pow_right 2
  have hqC:a.Coprime q:=(hq.coprime_iff_not_dvd.mpr (by
    intro h
    have h1:q∣4*q:=dvd_mul_left _ _
    have hOne:=Nat.dvd_sub h1 h
    have hE:4*q-a=1:=by unfold a;omega
    rw [hE] at hOne
    exact hq.not_dvd_one hOne)).symm
  obtain ⟨r,hrN,hr,hMod⟩:=Nat.forall_exists_prime_gt_and_modEq N
    (q:=4*q^2) (a:=a) (by positivity :4*q^2≠0) (h4.mul_right (hqC.pow_right 2))
  have h4m:=hMod.of_dvd (dvd_mul_right 4 (q^2))
  change r%4=a%4 at h4m
  have ha4:a%4=3:=by unfold a;omega
  have hQ2:=hMod.of_dvd (dvd_mul_left (q^2) 4)
  have hQ2':r+1≡4*q [MOD q^2]:=by
    have hh:=hQ2.add_right 1
    have hE:a+1=4*q:=by unfold a;omega
    rwa [hE] at hh
  have hQ':r+1≡4*q [MOD q]:=hQ2'.of_dvd (dvd_pow_self q (by decide :2≠0))
  have hDiv:q∣r+1:=Nat.modEq_zero_iff_dvd.mp (hQ'.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left q 4)))
  have hNo:¬q^2∣r+1:=by
    intro hh
    have h4Q:q^2∣4*q:=Nat.modEq_zero_iff_dvd.mp (hQ2'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hh))
    have hV:2≤v q (4*q):=(hq.pow_dvd_iff_le_factorization (by positivity :4*q≠0)).mp h4Q
    have hN:¬q∣4:=by intro h;have hh:=hq.dvd_of_dvd_pow (show q∣2^2 by simpa using h);exact (Nat.not_dvd_of_pos_of_lt (by decide :0<2) (by omega)) hh
    rw [v_mul (by decide :0<4) hq.pos,show v q 4=0 from Nat.factorization_eq_zero_of_not_dvd hN,
      show v q q=1 from hq.factorization_self] at hV
    omega
  have hv:1≤v q (r+1):=(hq.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp hDiv
  have hv':¬2≤v q (r+1):=fun h=>hNo ((hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr h)
  exact ⟨r,hrN,hr,h4m.trans ha4,by omega⟩

/-- The common binary budget is independent of q, for both adjacent
source shifts, by one separately funded q-credit prime. -/
theorem both_low_dyadic_small_budget {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p):
    ∃T M:ℕ,(T=p-1∨T=(p-1)*p)∧M%4=2∧∀a b:ℕ,0<a→0<b→
      (M∣b+v q (G 2 T)+1∨M∣b+v q (G 2 T)+2)→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hP:=UniformTwoParityLayers.binary_fermat hp hp3
  obtain ⟨T,hT,hT0,hPstep,hQstep⟩:=UniversalBinaryShift.adjacent_choice hp hq hpq hp3 (by omega :0<p-1) hP
  let E:=T*p-1
  obtain ⟨S,hCard,hS⟩:=DirichletLowDyadicPair.donor_pool hq (by omega) q E
  obtain ⟨r,hrB,hr,hr4,hrV⟩:=one_coupon hq (by omega) (N:=max q (S.sup id))
  have hrq:q<r:=(le_max_left _ _).trans_lt hrB
  have hrS:r∉S:=fun h=>(not_le_of_gt hrB) ((le_sup (f:=id) h).trans (le_max_right _ _))
  let M:=UniformLowDyadicStrip.period (insert r S)
  have hM:M%4=2:=UniformLowDyadicStrip.period_mod4 (by
    intro s hs
    rcases mem_insert.mp hs with rfl|hs
    · exact hr4
    · exact (hS s hs).2.2.1)
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  refine ⟨T,M,hT,hM,?_⟩
  intro a b ha hb h
  let k:=v q (G 2 T)
  have pool (B:ℕ) (hB:0<B) (hM:M∣B):
      ∃R:ℕ,0<R∧R.Coprime (p*q)∧R.Coprime 2∧R.Coprime r∧
        R∣G q B∧v q (sig R)=0∧2^E∣sig R:=by
    obtain ⟨R,hR,hRC,hR2,hRr,hPay,hNeu,hRes⟩:=TernaryReserve.collect (M:=r) hp hq (Gpos q B hB) S (by
      intro s hs
      have h:=hS s hs
      have hsP:=h.2.1
      have hsq:q<s:=h.1
      have hsr:s≠r:=fun hEq=>hrS (hEq ▸ hs)
      have hqr:q.Coprime s:=(Nat.coprime_primes hq hsP).mpr (ne_of_lt hsq)
      have hRet:s∣G q (s*(s-1)):=by simpa [Nat.totient_prime hsP,mul_comm] using geom_return hqr
      have hB':s*(s-1)∣B:=(UniformLowDyadicStrip.period_funds_each (mem_insert_of_mem hs) h.2.2.1).trans hM
      obtain ⟨K,hK⟩:=hB'
      have hPaid:s∣G q B:=by rw [hK];exact period_funding hRet
      have hNeutral:¬q∣s+1:=by
        intro hh
        have hz:=Nat.mod_eq_zero_of_dvd hh
        rw [Nat.add_mod,h.2.2.2,Nat.mod_eq_of_lt hq.one_lt] at hz
        rw [Nat.mod_eq_of_lt (by omega :2<q)] at hz
        omega
      exact ⟨hsP,by omega,by omega,by omega,fun hh=>hsr ((Nat.prime_dvd_prime_iff_eq hsP hr).mp hh),hPaid,hNeutral⟩)
    rw [hCard] at hRes
    exact ⟨R,hR,hRC,hR2,hRr,hPay,hNeu,hRes⟩
  rcases h with h|h
  · obtain ⟨R,hR,hRC,hR2,_,hPay,hNeu,hRes⟩:=pool (b+k+1) (by omega) h
    exact UniformNeutralShift.close hp hq hpq hp3 ha hb hg hGate hT0 hPstep hQstep hR hRC hR2 hPay hNeu hRes
  · let B:=b+k+2
    obtain ⟨R,hR,hRC,hR2,hRr,hPay,hNeu,hRes⟩:=pool B (by unfold B;omega) h
    have hqr:q.Coprime r:=(Nat.coprime_primes hq hr).mpr (ne_of_lt hrq)
    have hRet:r∣G q (r*(r-1)):=by simpa [Nat.totient_prime hr,mul_comm] using geom_return hqr
    have hB':r*(r-1)∣B:=(UniformLowDyadicStrip.period_funds_each (mem_insert_self _ _) hr4).trans h
    obtain ⟨K,hK⟩:=hB'
    have hrPay:r∣G q B:=by rw [hK];exact period_funding hRet
    have hrRC:r.Coprime (p*q):=((Nat.coprime_primes hr hp).mpr (by omega)).mul_right ((Nat.coprime_primes hr hq).mpr (by omega))
    have hr2:r.Coprime 2:=(Nat.coprime_primes hr Nat.prime_two).mpr (by omega)
    have hs:sig (R*r)=sig R*(r+1):=by rw [sigmul hRr,sigprime hr]
    have hShift:v q (sig (R*r))=1:=by rw [hs,v_mul (sig_pos hR) (Nat.succ_pos _),hNeu,hrV,zero_add]
    have hPay':R*r∣G q (b+v q (G 2 T)+v q (sig (R*r))+1):=by
      rw [hShift]
      change R*r∣G q (b+k+1+1)
      exact hRr.mul_dvd_of_dvd_of_dvd hPay hrPay
    have hRes':2^(T*p-1)∣sig (R*r):=by rw [hs];exact dvd_mul_of_dvd_left hRes _
    exact ShiftedCommonReserve.close hp hq hpq hp3 ha hb hg hGate hT0 hPstep hQstep
      (Nat.mul_pos hR hr.pos) (hRC.mul_left hrRC) (hR2.mul_left hr2) hPay' hRes'
#print axioms one_coupon
#print axioms both_low_dyadic_small_budget
end ParityCoupon
