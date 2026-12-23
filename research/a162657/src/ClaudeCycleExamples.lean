import ClaudeWalkNegativeCertificates
import RankTwoFiniteSCC
namespace ClaudeCycleExamples
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 10000000

theorem prime_bank {p e:ℕ} (hp:p.Prime) (he:0<e):SCCRankBound.Bank 2 (p^e) := by
  have hH:1<p^e:=one_lt_pow₀ hp.one_lt he.ne'
  have hCard:(p^e).primeFactors.card≤2:=by rw [Nat.primeFactors_pow _ he.ne',hp.primeFactors];simp
  simpa [sig] using SCCRankBound.Bank.first (K:=2) hH hCard SCCRankBound.Bank.empty (Nat.coprime_one_right _) (by simp [sig])

theorem pair_bank {p r a b:ℕ} (hp:p.Prime) (hr:r.Prime) (_hne:p≠r) (ha:0<a) (hb:0<b):SCCRankBound.Bank 2 (p^a*r^b) := by
  have hP:1<p^a:=one_lt_pow₀ hp.one_lt ha.ne'
  have hR:1<r^b:=one_lt_pow₀ hr.one_lt hb.ne'
  have hH:1<p^a*r^b:=hP.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hCard:(p^a*r^b).primeFactors.card≤2:=by
    rw [Nat.primeFactors_mul (pow_pos hp.pos _).ne' (pow_pos hr.pos _).ne',Nat.primeFactors_pow _ ha.ne',Nat.primeFactors_pow _ hb.ne',hp.primeFactors,hr.primeFactors]
    exact card_le_two
  simpa [sig] using SCCRankBound.Bank.first (K:=2) hH hCard SCCRankBound.Bank.empty (Nat.coprime_one_right _) (by simp [sig])

theorem ex96 : ∃m:ℕ,0<m∧Den m=96∧SCCRankBound.Bank 2 m:=by
  let H:ℕ:=2^8*73
  have hSig:sig H=37814:=by unfold H;rw [sigmul (by decide : (2^8:ℕ).Coprime 73),gpow Nat.prime_two,sigprime (by decide : (73:ℕ).Prime)];decide
  have hB:SCCRankBound.Bank 2 H:=by unfold H;rw [show (73:ℕ)=73^1 by decide];exact pair_bank Nat.prime_two (by decide) (by decide) (by decide) (by decide)
  have hBank:SCCRankBound.Bank 2 (3*H):=SCCRankBound.Bank.first (by decide) (by rw [(by decide : (3:ℕ).Prime).primeFactors];simp) hB (by decide) (by rw [hSig];decide)
  have hS:sig (3*H)=151256:=by rw [sigmul (by decide : (3:ℕ).Coprime H),sigprime (by decide : (3:ℕ).Prime),hSig] <;> decide
  refine ⟨3*H,by decide,?_,hBank⟩
  exact (ExactResidualWitness.exact_iff (by decide :0<96) (by decide :0<3*H) (by decide :0<259) (by rw [hS];decide)).mpr (by decide)

theorem ex_family (a:ℕ) (ha:0<a) (he:a%2=0) (hNo:¬11∣G 2 (a+3)):
    ∃m:ℕ,0<m∧Den m=2^a*3^3∧SCCRankBound.Bank 2 m:=by
  let H:ℕ:=3^4*11
  have hSig:sig H=1452:=by unfold H;rw [sigmul (by decide : (3^4:ℕ).Coprime 11),gpow (by decide : (3:ℕ).Prime),sigprime (by decide : (11:ℕ).Prime)];decide
  have hRank:H.primeFactors.card≤2:=by unfold H;rw [Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_pow _ (by decide),(by decide : (3:ℕ).Prime).primeFactors,(by decide : (11:ℕ).Prime).primeFactors];decide
  have hG3:¬3∣G 2 (a+3):=by
    have hOdd:Odd (a+3):=Nat.odd_iff.mpr (by omega)
    have hh:G 2 (a+3)%3=1:=by
      obtain ⟨k,hk⟩:=hOdd
      rw [hk]
      -- 2^(2k+1)=-1 modulo 3, and G2 length is one less.
      have hG:G 2 (2*k+1)=2^(2*k+1)-1:=by simpa using G_sub_one 2 (2*k+1) (by decide)
      rw [hG,show 2^(2*k+1)=4^k*2 by rw [pow_succ,pow_mul];norm_num]
      have hMod:4^k%3=1:=by rw [Nat.pow_mod];norm_num
      omega
    exact fun hd=>by have h:=Nat.mod_eq_zero_of_dvd hd;omega
  have hQuiet:H.Coprime (sig (2^(a+2))):=by
    unfold H
    rw [gpow Nat.prime_two,show a+2+1=a+3 by omega]
    exact (((by decide : (3:ℕ).Prime).coprime_iff_not_dvd.mpr hG3).pow_left _).mul_left ((by decide : (11:ℕ).Prime).coprime_iff_not_dvd.mpr hNo)
  have hC:H.Coprime (2^(a+2)):=((by decide :H.Coprime 2).pow_right _)
  have hBank:SCCRankBound.Bank 2 (H*2^(a+2)):=SCCRankBound.Bank.first (by decide) hRank (prime_bank Nat.prime_two (by omega)) hC hQuiet
  let m:=2^(a+2)*3^4*11
  have hD:Den m=2^a*3^3:=by
    have hHPos:0<11:=by decide
    have hP0:v 2 (G 3 (4+1))=0:=Nat.factorization_eq_zero_of_not_dvd (by decide)
    have hQ0:v 3 (G 2 (a+2+1))=0:=by exact Nat.factorization_eq_zero_of_not_dvd hG3
    have hS:v 2 (sig 11)=2:=by rw [sigprime (by decide : (11:ℕ).Prime),show (11+1:ℕ)=2^2*3 by decide,v_mul (by decide :0<2^2) (by decide :0<3),v_qpow Nat.prime_two];simp;exact Nat.factorization_eq_zero_of_not_dvd (by decide)
    have hT:v 3 (sig 11)=1:=by rw [sigprime (by decide : (11:ℕ).Prime),show (11+1:ℕ)=3*4 by decide,v_mul (by decide :0<3) (by decide :0<4),show v 3 3=1 from (by decide : (3:ℕ).Prime).factorization_self,show v 3 4=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
    have hDen11:Den 11=11:=by simpa using OneCarrierDonor.den_prime_pow (by decide : (11:ℕ).Prime) 1
    have hPaid:Den 11∣G 2 (a+2+1)*G 3 (4+1):=by
      rw [hDen11]
      exact (by decide :11∣G 3 (4+1)).trans (dvd_mul_left _ _)
    exact (PairFundedModes.funded_ledger Nat.prime_two (by decide : (3:ℕ).Prime) (by decide) ha (by decide :0<3) hHPos (by decide)).mpr ⟨by omega,by omega,hPaid⟩
  exact ⟨m,by unfold m;positivity,hD,by unfold m H at *;convert hBank using 1 <;> ring⟩

theorem ex108 : ∃m:ℕ,0<m∧Den m=108∧SCCRankBound.Bank 2 m:=by simpa using ex_family 2 (by decide) (by decide) (by decide)
theorem ex432 : ∃m:ℕ,0<m∧Den m=432∧SCCRankBound.Bank 2 m:=by simpa using ex_family 4 (by decide) (by decide) (by decide)
theorem ex1728 : ∃m:ℕ,0<m∧Den m=1728∧SCCRankBound.Bank 2 m:=by simpa using ex_family 6 (by decide) (by decide) (by decide)
#print axioms ex96
#print axioms ex_family
end ClaudeCycleExamples
