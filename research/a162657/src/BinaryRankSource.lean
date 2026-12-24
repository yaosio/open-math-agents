import RankCoprimeWindow
import MultiSource
import UniversalBinaryShift
namespace BinaryRankSource
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid MultiSource
open scoped BigOperators
set_option maxHeartbeats 15000000

/-- A bounded offset makes any row quiet at a finite target
support, using at most one forbidden prime per return gate. -/
theorem quiet_offset {P:Finset ℕ} (hP:PrimeSet P) {p:ℕ} (hp:p∈P) (b:ℕ) (hb:0<b):
    ∃t:ℕ,0<t∧t≤P.card.factorial∧QuietAt P p (b+t):=by
  obtain ⟨t,ht,hBound,hQuiet⟩:=OneCarrierWindow.quiet_window hP hp (b-1)
  exact ⟨t,ht,hBound,by simpa only [show b-1+t+1=b+t by omega] using hQuiet⟩

/-- One binary row supplies independent bounded steering credits
to every non-anchor coordinate of an arbitrary odd prime set.
The anchor's credit is constant. A single explicit dyadic source
progression therefore realizes all other exponents independently. -/
theorem all_odd_rank_source {P:Finset ℕ} (hP:PrimeSet P)
    (hOdd:∀r∈P,r≠2) {s:ℕ} (hs:s∈P):
    ∃J E:ℕ,0<E∧J=v s (G 2 (∏r∈P,(r-1)))∧
      E=2^((∏r∈P,(r-1))*PowProd P (fun r=>if r=s then 0 else P.card.factorial)-1)∧
      ∀a:ℕ→ℕ,E∣a s+J+1→∃m:ℕ,0<m∧Den m=PowProd P a:=by
  classical
  let T0:=∏r∈P,(r-1)
  have hT0:0<T0:=prod_pos fun r hr=>by have hh:=(hP r hr).two_le;omega
  have hReturn:∀r∈P,r∣G 2 T0:=by
    intro r hr
    have hr3:2<r:=by have hh:=(hP r hr).two_le;have hh':=hOdd r hr;omega
    have hF:=natural_fermat (hP r hr) (by decide:0<(2:ℕ))
      (fun h=>(not_le_of_gt hr3) (Nat.le_of_dvd (by decide:0<(2:ℕ)) h))
    have hEq:=G_sub_one 2 (r-1) (by decide)
    simp only [Nat.reduceSubDiff,one_mul] at hEq
    have hR:r∣G 2 (r-1):=by simpa [hEq] using hF
    have hPeriod:r-1∣T0:=Finset.dvd_prod_of_mem (fun r=>r-1) hr
    obtain ⟨k,hk⟩:=hPeriod
    rw [hk]
    exact period_funding hR
  let C:=P.card.factorial
  let Tmax:=T0*PowProd P (fun r=>if r=s then 0 else C)
  let J:=v s (G 2 T0)
  let E:=2^(Tmax-1)
  have hE:0<E:=pow_pos (by decide) _
  refine ⟨J,E,hE,rfl,rfl,?_⟩
  intro a hFund
  let F:=G s (a s+J+1)
  let c0 (r:ℕ):ℕ:=v r (G 2 T0)
  let i (r:ℕ):ℕ:=v r F
  have hiS:i s=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd (hP s hs).one_lt (by omega))
  have hChoice (r:ℕ) (hr:r∈P.erase s):
      ∃t:ℕ,0<t∧t≤C∧QuietAt P r (a r+c0 r+i r+1+t):=
    quiet_offset hP (mem_erase.mp hr).2 _ (by omega)
  let t (r:ℕ):ℕ:=if h:r∈P.erase s then Classical.choose (hChoice r h) else 0
  have ht (r:ℕ) (hr:r∈P.erase s):0<t r∧t r≤C∧QuietAt P r (a r+c0 r+i r+1+t r):=by
    simpa only [t,dif_pos hr] using Classical.choose_spec (hChoice r hr)
  have htS:t s=0:=by simp [t]
  have hTbound:PowProd P t≤PowProd P (fun r=>if r=s then 0 else C):=by
    unfold PowProd
    apply prod_le_prod'
    intro r hr
    apply Nat.pow_le_pow_right (hP r hr).pos
    change t r ≤ if r=s then 0 else C
    by_cases h:r∈P.erase s
    · rw [if_neg (mem_erase.mp h).1]
      exact (ht r h).2.1
    · unfold t;rw [dif_neg h];exact Nat.zero_le _
  let T:=T0*PowProd P t
  have hT:0<T:=Nat.mul_pos hT0 (pow_prod_pos hP _)
  let H:=2^(T-1)
  have hH:0<H:=pow_pos (by decide) _
  have hHT:H∣E:=pow_dvd_pow 2 (by have hh:=Nat.mul_le_mul_left T0 hTbound; unfold T Tmax at *;omega)
  have hHF:H∣F:=hHT.trans (UniversalBinaryShift.dyadic_fund ((hP s hs).odd_of_ne_two (hOdd s hs)) hFund)
  have hSig:sig H=G 2 T:=by unfold H;rw [gpow Nat.prime_two,show T-1+1=T by omega]
  have hC (r:ℕ) (hr:r∈P):v r (sig H)=c0 r+t r:=by
    rw [hSig]
    have hAct:=UniformOddTowerSize.carry_active (hP r hr) (hOdd r hr) (by decide:1<(2:ℕ)) hT0 hT (hReturn r hr)
      (dvd_mul_right T0 (PowProd P t))
    rw [show T/T0=PowProd P t by unfold T;rw [Nat.mul_div_cancel_left _ hT0],powprod_v hP t r,if_pos hr] at hAct
    exact hAct
  let c (r:ℕ):ℕ:=c0 r+t r
  let e (r:ℕ):ℕ:=a r+c r+i r
  have heS:e s=a s+J:=by unfold e c J;rw [htS,hiS,add_zero,add_zero]
  have h2C:(2:ℕ).Coprime (BaseProd P):=Nat.Coprime.prod_right fun r hr=>
    (Nat.coprime_primes Nat.prime_two (hP r hr)).mpr (hOdd r hr).symm
  have hHC:H.Coprime (BaseProd P):=h2C.pow_left _
  obtain ⟨U,hU,hUC⟩:=extract_prime_set hP (sig_pos hH).ne'
  have hProd:PowProd P (fun r=>(sig H).factorization r)=PowProd P c:=by
    unfold PowProd
    apply prod_congr rfl
    intro r hr
    exact congrArg (fun x=>r^x) (hC r hr)
  rw [hProd] at hU
  let W:=∏r∈P.erase s,G r (e r+1)
  have hW:0<W:=prod_pos fun r hr=>Gpos _ _ (by omega)
  have hWC:W.Coprime (BaseProd P):=Nat.Coprime.prod_left (by
    intro r hr
    have hh:=(ht r hr).2.2
    have he:e r+1=a r+c0 r+i r+1+t r:=by unfold e c;omega
    rw [he];exact hh)
  have hRows:sig (PowProd P e)=F*W:=by
    rw [sigma_product hP,←Finset.mul_prod_erase P (fun r=>G r (e r+1)) hs,heS]
  have hPaid:H∣sig (PowProd P e):=hRows.symm ▸ dvd_mul_of_dvd_left hHF W
  have hVal:∀r∈P,v r (sig (PowProd P e))=i r:=by
    intro r hr
    rw [hRows,v_mul (Gpos _ _ (by omega)) hW]
    have hz:v r W=0:=factorization_coprime_zero (hP r hr) ((Nat.coprime_prod_right_iff.mp hWC) r hr).symm
    rw [hz,add_zero]
  exact funded_rank_certificate hP hH hHC hHC hUC hPaid hVal (by rw [hU])

#print axioms quiet_offset
#print axioms all_odd_rank_source
end BinaryRankSource
