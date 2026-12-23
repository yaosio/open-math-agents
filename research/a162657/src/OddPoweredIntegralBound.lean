import PairGateContraction
namespace OddPoweredIntegralBound
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 6000000

/-- The binary valuation and an elementary abundance ceiling suffice
for a small integral-index bound, uniformly in the powered exponent. -/
theorem numeric_index_cap {k s:ℕ} (hK:4*3^s*k≤9*4^s) (hDiv:2^s∣2*k) (hk:0<k):k≤4:=by
  have hLower:2^s≤2*k:=Nat.le_of_dvd (by omega) hDiv
  have hMass:2*6^s≤9*4^s:=by
    calc
      _=2*3^s*2^s:=by change 2*(3*2)^s=2*3^s*2^s;rw [mul_pow];ring
      _≤2*3^s*(2*k):=Nat.mul_le_mul_left _ hLower
      _=4*3^s*k:=by ring
      _≤_:=hK
  have hs:s≤3:=by
    by_contra! hn
    have hGrow:∀ t:ℕ,2*6^(4+t)>9*4^(4+t):=by
      intro t
      induction t with
      | zero=>decide
      | succ t ih=>
        rw [show 4+(t+1)=(4+t)+1 by omega,pow_succ,pow_succ]
        have h1:=Nat.mul_lt_mul_of_pos_right ih (by decide:0<6)
        have h2:=Nat.mul_le_mul_left (9*4^(4+t)) (by decide:4≤6)
        rw [mul_assoc] at h1
        nlinarith only [h1,h2]
    have h:=hGrow (s-4)
    rw [show 4+(s-4)=s by omega] at h
    omega
  interval_cases s <;> norm_num at hK hDiv <;> omega

/-- A factor-two external reserve doubles, at most, the previous
integral index bound. This is exactly the scale of the unshifted
base gate q+1=2p after removing the target prime p. -/
theorem numeric_half_cap {k s:ℕ} (hK:4*3^s*k≤18*4^s) (hDiv:2^s∣k) (hk:0<k):k≤8:=by
  have hLower:2^s≤k:=Nat.le_of_dvd hk hDiv
  have hMass:2*6^s≤9*4^s:=by
    have hh:4*6^s≤18*4^s:=by
      calc
        _=4*3^s*2^s:=by change 4*(3*2)^s=4*3^s*2^s;rw [mul_pow];ring
        _≤4*3^s*k:=Nat.mul_le_mul_left _ hLower
        _≤_:=hK
    omega
  have hs:s≤3:=by
    by_contra! hn
    have hGrow:∀ t:ℕ,2*6^(4+t)>9*4^(4+t):=by
      intro t
      induction t with
      | zero=>decide
      | succ t ih=>
        rw [show 4+(t+1)=(4+t)+1 by omega,pow_succ,pow_succ]
        have h1:=Nat.mul_lt_mul_of_pos_right ih (by decide:0<6)
        have h2:=Nat.mul_le_mul_left (9*4^(4+t)) (by decide:4≤6)
        rw [mul_assoc] at h1
        nlinarith only [h1,h2]
    have h:=hGrow (s-4)
    rw [show 4+(s-4)=s by omega] at h
    omega
  interval_cases s <;> norm_num at hK hDiv <;> omega

/-- Odd prime-power rows have abundancy less than 3/2. -/
theorem odd_row_bound {r e:ℕ} (hr:3≤r):2*G r (e+1)≤3*r^e:=by
  -- Use the row recurrence to avoid divisions or subtraction identities.
  induction e with
  | zero=>simp [G]
  | succ e ih=>
    rw [show e+1+1=(e+1)+1 by rfl,Gsucc,pow_succ]
    have h:=Nat.mul_le_mul_left (r^e) hr
    calc
      _=2*G r (e+1)+2*(r^e*r):=by ring
      _≤3*r^e+2*(r^e*r):=Nat.add_le_add_right ih _
      _≤3*(r^e*r):=by nlinarith only [h]

/-- Each odd squarefree row provides one binary unit, and its
abundancy factor is at most 4/3. -/
theorem sq_row_bound {S:Finset ℕ} (hS:∀p∈S,3≤p):
    3^S.card*(∏p∈S,(p+1))≤4^S.card*(∏p∈S,p):=by
  rw [←prod_const,←prod_mul_distrib,←prod_const,←prod_mul_distrib]
  exact prod_le_prod' (fun p hp=>by have h:=hS p hp;omega)
/-- Integral-abundancy blocks with at most one powered odd prime and
at most one binary factor have index at most four, even with arbitrarily
many squarefree odd primes. -/
theorem block_bounds {S:Finset ℕ} {r e b:ℕ} (hr:r.Prime) (hr3:3≤r)
    (hS:PrimeSet S) (hOdd:∀p∈S,3≤p) (hrS:r∉S) (hb:b≤1) :let m:=(2^b*r^e)*BaseProd S
    0<m ∧ v 2 m=b ∧ S.card≤v 2 (sig m) ∧ 4*3^S.card*sig m≤9*4^S.card*m:=by
  let U:=BaseProd S
  let T:=∏p∈S,(p+1)
  let m:=(2^b*r^e)*U
  have hUpos:0<U:=by unfold U BaseProd;exact prod_pos (fun p hp=>(hS p hp).pos)
  have hm:0<m:=Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hr.pos _)) hUpos
  have h2r:Nat.Coprime 2 r:=(Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  have h2U:Nat.Coprime 2 U:=by
    unfold U BaseProd
    exact Nat.Coprime.prod_right (fun p hp=>(Nat.coprime_primes Nat.prime_two (hS p hp)).mpr (by have h:=hOdd p hp;omega))
  have hrU:r.Coprime U:=by
    unfold U BaseProd
    exact Nat.Coprime.prod_right (fun p hp=>(Nat.coprime_primes hr (hS p hp)).mpr (fun h=>hrS (h.symm ▸ hp)))
  have hSigU:sig U=T:=by
    have h:PowProd S (fun _=>1)=U:=by simp [PowProd,U,BaseProd]
    rw [←h,sigma_product hS]
    unfold T
    apply prod_congr rfl
    intro p hp
    simp [G,Finset.sum_range_succ,add_comm]
  have hSig:sig m=G 2 (b+1)*G r (e+1)*T:=by
    unfold m
    rw [sigmul ((h2U.pow_left b).mul_left (hrU.pow_left e)),sigmul ((h2r.pow_left b).pow_right e),gpow Nat.prime_two,gpow hr,hSigU]
  have hTpow:2^S.card∣T:=by
    unfold T
    rw [←prod_const]
    apply prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨z,hz⟩:=(hS p hp).odd_of_ne_two (by have hh:=hOdd p hp;omega)
    exact ⟨z+1,by omega⟩
  have hDiv:2^S.card∣sig m:=hSig ▸ (hTpow.trans (dvd_mul_left _ _))
  have hVal:= (Nat.prime_two.pow_dvd_iff_le_factorization (sig_pos hm).ne').mp hDiv
  have hVU:v 2 U=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp h2U)
  have hVR:v 2 (r^e)=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp (h2r.pow_right e))
  have hVM:v 2 m=b:=by
    unfold m
    rw [v_mul (Nat.mul_pos (pow_pos (by decide:0<2) _) (pow_pos hr.pos _)) hUpos,hVU,add_zero,
      v_mul (pow_pos (by decide:0<2) _) (pow_pos hr.pos _),hVR,add_zero,v_qpow Nat.prime_two,if_pos rfl]
  change S.card≤v 2 (sig m) at hVal
  have hB2:2*G 2 (b+1)≤3*2^b:=by interval_cases b <;> decide
  have hBr:=odd_row_bound (e:=e) hr3
  have hBT:=sq_row_bound hOdd
  have hBound:4*3^S.card*sig m≤9*4^S.card*m:=by
    calc
      _=(2*G 2 (b+1))*(2*G r (e+1))*(3^S.card*T):=by rw [hSig];ring
      _≤(3*2^b)*(3*r^e)*(4^S.card*U):=Nat.mul_le_mul (Nat.mul_le_mul hB2 hBr) hBT
      _=_:=by unfold m;ring
  exact ⟨hm,hVM,hVal,hBound⟩

theorem integral_cap {S:Finset ℕ} {r e b k:ℕ} (hr:r.Prime) (hr3:3≤r)
    (hS:PrimeSet S) (hOdd:∀p∈S,3≤p) (hrS:r∉S) (hb:b≤1) (hk:0<k)
    (hInt:sig ((2^b*r^e)*BaseProd S)=k*((2^b*r^e)*BaseProd S)) :k≤4:=by
  let m:=(2^b*r^e)*BaseProd S
  obtain ⟨hm,hV,hSig,hBound⟩:=block_bounds (e:=e) hr hr3 hS hOdd hrS hb
  change 0<m at hm
  change sig m=k*m at hInt
  change v 2 m=b at hV
  change S.card≤v 2 (sig m) at hSig
  change 4*3^S.card*sig m≤9*4^S.card*m at hBound
  rw [hInt,v_mul hk hm,hV] at hSig
  have hDivK:2^S.card∣2*k:= (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_pos (by decide :0<2) hk).ne').mpr (by
    change S.card≤v 2 (2*k)
    rw [v_mul (by decide :0<2) hk,show v 2 2=1 from Nat.prime_two.factorization_self];omega)
  rw [hInt,←mul_assoc] at hBound
  exact numeric_index_cap (Nat.le_of_mul_le_mul_right hBound hm) hDivK hk

/-- If the external stock is just two, a block with only one odd
powered row and squarefree other auxiliaries cannot supply a large
prime as its integralized numerator. -/
theorem half_integral_cap {S:Finset ℕ} {r e b k:ℕ} (hr:r.Prime) (hr3:3≤r)
    (hS:PrimeSet S) (hOdd:∀p∈S,3≤p) (hrS:r∉S) (hb:b≤1) (hk:0<k)
    (hInt:2*sig ((2^b*r^e)*BaseProd S)=k*((2^b*r^e)*BaseProd S)) :k≤8:=by
  let m:=(2^b*r^e)*BaseProd S
  obtain ⟨hm,hV,hSig,hBound⟩:=block_bounds (e:=e) hr hr3 hS hOdd hrS hb
  change 0<m at hm
  change 2*sig m=k*m at hInt
  change v 2 m=b at hV
  change S.card≤v 2 (sig m) at hSig
  change 4*3^S.card*sig m≤9*4^S.card*m at hBound
  have hVInt:=congrArg (v 2) hInt
  rw [v_mul (by decide :0<2) (sig_pos hm),show v 2 2=1 from Nat.prime_two.factorization_self,
    v_mul hk hm,hV] at hVInt
  have hDivK:2^S.card∣k:= (Nat.prime_two.pow_dvd_iff_le_factorization hk.ne').mpr (by change S.card≤v 2 k;omega)
  have hB:4*3^S.card*k*m≤18*4^S.card*m:=by
    calc
      _=4*3^S.card*(k*m):=by ring
      _=4*3^S.card*(2*sig m):=by rw [hInt]
      _=2*(4*3^S.card*sig m):=by ring
      _≤2*(9*4^S.card*m):=Nat.mul_le_mul_left _ hBound
      _=_:=by ring
  exact numeric_half_cap (Nat.le_of_mul_le_mul_right hB hm) hDivK hk
#print axioms half_integral_cap
#print axioms integral_cap
#print axioms numeric_index_cap
#print axioms odd_row_bound
#print axioms sq_row_bound
end OddPoweredIntegralBound
