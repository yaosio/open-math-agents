import UniformTwoParityLayers
import Mathlib.NumberTheory.LSeries.PrimesInAP
namespace DirichletLowDyadicPair
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 10000000

/-- A supply prime 3 mod 4 and 1 mod q is neutral at q, regardless
of its size. Dirichlet's theorem is in Mathlib; the CRT residue is
explicitly 2q+1 mod 4q. -/
theorem neutral_prime {q N:ℕ} (hq:q.Prime) (hq3:3≤q):
    ∃r:ℕ,N<r∧r.Prime∧r%4=3∧r%q=1:=by
  let a:=2*q+1
  have h2:a.Coprime 2:=(Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h;have hh:=Nat.mod_eq_zero_of_dvd h;unfold a at hh;omega)).symm
  have h4:a.Coprime 4:=by simpa using h2.pow_right 2
  have hqC:a.Coprime q:=(hq.coprime_iff_not_dvd.mpr (by
    intro h
    have h1:q∣2*q:=dvd_mul_left _ _
    have hOne:=Nat.dvd_sub h h1
    have hE:a-2*q=1:=by unfold a;omega
    rw [hE] at hOne
    exact hq.not_dvd_one hOne)).symm
  obtain ⟨r,hrN,hr,hMod⟩:=Nat.forall_exists_prime_gt_and_modEq N
    (q:=4*q) (a:=a) (by positivity :4*q≠0) (h4.mul_right hqC)
  have hM4:=hMod.of_dvd (dvd_mul_right 4 q)
  have hMq:=hMod.of_dvd (dvd_mul_left q 4)
  change r%4=a%4 at hM4
  change r%q=a%q at hMq
  have hqO:=Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have ha4:a%4=3:=by unfold a;omega
  have haq:a%q=1:=by
    unfold a
    have hh:(2*q)%q=0:=Nat.mod_eq_zero_of_dvd (dvd_mul_left q 2)
    rw [Nat.add_mod,hh,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hq.one_lt]
  exact ⟨r,hrN,hr,hM4.trans ha4,hMq.trans haq⟩

theorem donor_pool {q:ℕ} (hq:q.Prime) (hq3:3≤q) (N k:ℕ):
    ∃S:Finset ℕ,S.card=k∧∀r∈S,N<r∧r.Prime∧r%4=3∧r%q=1:=by
  classical
  induction k with
  | zero=>exact ⟨∅,by simp,by simp⟩
  | succ k ih=>
    obtain ⟨S,hCard,hS⟩:=ih
    obtain ⟨r,hr,hrP,hr4,hrq⟩:=neutral_prime hq hq3 (N:=max N (S.sup id))
    have hrS:r∉S:=fun h=> (not_le_of_gt hr) ((le_sup (f:=id) h).trans (le_max_right _ _))
    refine ⟨insert r S,by rw [card_insert_of_notMem hrS,hCard],?_⟩
    intro s hs
    rcases mem_insert.mp hs with rfl|hs
    · exact ⟨(le_max_left _ _).trans_lt hr,hrP,hr4,hrq⟩
    · exact hS s hs

theorem pool_close {p q a b T g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hT:0<T) (hPstep:v p (G 2 (T*p))=v p (G 2 T)+1)
    (hQstep:v q (G 2 (T*p))=v q (G 2 T))
    (S:Finset ℕ) (hS:∀r∈S,r.Prime∧r%4=3∧q<r∧r%q=1)
    (hCard:T*p-1≤S.card) (hPer:UniformLowDyadicStrip.period S∣b+v q (G 2 T)+1):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let B:=b+v q (G 2 T)+1
  have hB:0<B:=by unfold B;omega
  obtain ⟨R,hR,hRC,hR2,_,hPay,hQuiet,hRes⟩:=TernaryReserve.collect (M:=1) hp hq
    (Gpos q B hB) S (by
      intro r hr
      have h:=hS r hr
      have hrq:r≠q:=ne_of_gt h.2.2.1
      have hqr:q.Coprime r:=(Nat.coprime_primes hq h.1).mpr hrq.symm
      have hReturn:r∣G q (r*(r-1)):=by
        have hh:=geom_return hqr
        simpa [Nat.totient_prime h.1,mul_comm] using hh
      have hRet:r*(r-1)∣B:=(UniformLowDyadicStrip.period_funds_each hr h.2.1).trans hPer
      obtain ⟨k,hk⟩:=hRet
      have hPaid:r∣G q B:=by rw [hk];exact period_funding hReturn
      have hNeu:¬q∣r+1:=by
        intro hh
        have hz:=Nat.mod_eq_zero_of_dvd hh
        rw [Nat.add_mod,h.2.2.2,Nat.mod_eq_of_lt hq.one_lt] at hz
        have hq3:2<q:=by omega
        rw [Nat.mod_eq_of_lt hq3] at hz
        omega
      exact ⟨h.1,by have:=h.2.1;omega,by have:=h.2.2.1;omega,hrq,h.1.not_dvd_one,hPaid,hNeu⟩)
  exact UniformNeutralShift.close hp hq hpq hp3 ha hb hg hGate hT hPstep hQstep hR hRC hR2 hPay hQuiet
    ((pow_dvd_pow 2 hCard).trans hRes)

/-- EVERY odd prime pair has two complete receiver-exponent strips
with adjacent source shifts and a modulus of binary valuation one.
The donor primes are individually source-neutral by Dirichlet.
No condition on q modulo four, and both parities occur. -/
theorem both_low_dyadic {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p):
    ∃M t:ℕ,M%4=2∧∀a b:ℕ,0<a→0<b→
      (M∣b+t+1∨M∣b+t+2)→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let L:=(p-1).lcm (q-1)
  have hL:0<L:=Nat.lcm_pos (by omega) (by omega)
  have hpL:p∣G 2 L:=by
    obtain ⟨k,hk⟩:=(Nat.dvd_lcm_left (p-1) (q-1))
    change L=(p-1)*k at hk
    rw [hk]
    exact period_funding (UniformTwoParityLayers.binary_fermat hp hp3)
  have hqL:q∣G 2 L:=by
    obtain ⟨k,hk⟩:=(Nat.dvd_lcm_right (p-1) (q-1))
    change L=(q-1)*k at hk
    rw [hk]
    exact period_funding (UniformTwoParityLayers.binary_fermat hq (by omega))
  obtain ⟨S,hCard,hS⟩:=donor_pool hq (by omega) q (L*q*p)
  let M:=UniformLowDyadicStrip.period S
  let t:=v q (G 2 L)
  have hM:M%4=2:=UniformLowDyadicStrip.period_mod4 (fun r hr=>(hS r hr).2.2.1)
  have hPool:∀r∈S,r.Prime∧r%4=3∧q<r∧r%q=1:=fun r hr=>⟨(hS r hr).2.1,(hS r hr).2.2.1,(hS r hr).1,(hS r hr).2.2.2⟩
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  refine ⟨M,t,hM,?_⟩
  intro a b ha hb h
  rcases h with h|h
  · have hCount:L*p-1≤S.card:=by
      rw [hCard]
      have hh:=Nat.le_mul_of_pos_right L hq.pos
      have :=Nat.mul_le_mul_right p hh
      omega
    exact pool_close hp hq hpq hp3 ha hb hg hGate hL
      (UniversalBinaryShift.p_step hp hp3 hL hpL) (UniversalBinaryShift.q_step hp hq hpq hp3 hL hqL)
      S hPool hCount h
  · have hLq:0<L*q:=Nat.mul_pos hL hq.pos
    have hpLq:p∣G 2 (L*q):=period_funding hpL
    have hqLq:q∣G 2 (L*q):=period_funding hqL
    have hQstep:=UniversalBinaryShift.p_step hq (by omega) hL hqL
    have hPer:M∣b+v q (G 2 (L*q))+1:=by rw [hQstep];change M∣b+(t+1)+1;convert h using 1;omega
    exact pool_close hp hq hpq hp3 ha hb hg hGate hLq
      (UniversalBinaryShift.p_step hp hp3 hLq hpLq) (UniversalBinaryShift.q_step hp hq hpq hp3 hLq hqLq)
      S hPool (by rw [hCard];omega) hPer
#print axioms neutral_prime
#print axioms both_low_dyadic
end DirichletLowDyadicPair
