import RankThreeSaturationComplete
namespace EvenPerfectTriple
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open CyclicBlockWalk RankTwoSaturation
set_option maxHeartbeats 9000000

/-- Elementary divisor-sum lower bound from any proper nontrivial
divisor. Used to exclude an even perfect block of three primes. -/
theorem sigma_three_divisors {n d:ℕ} (hn:0<n) (hd:1<d) (hdn:d<n) (hD:d∣n):
    n+d+1≤sig n:=by
  classical
  have hSub:({1,d,n}:Finset ℕ)⊆n.divisors:=by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact Nat.one_mem_divisors.mpr hn.ne'
    · exact Nat.mem_divisors.mpr ⟨hD,hn.ne'⟩
    · exact Nat.mem_divisors_self _ hn.ne'
  have hh:=sum_le_sum_of_subset_of_nonneg (f:=fun d:ℕ=>d) hSub (fun _ _ _=>Nat.zero_le _)
  rw [sum_insert (by simp;omega : (1:ℕ)∉({d,n}:Finset ℕ)),sum_pair (by omega :d≠n)] at hh
  unfold sig
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  omega

/-- Euclid–Euler's usual divisor-sum argument, specialized to
a binary row and two distinct odd prime rows. No external
perfect-number classification is assumed. -/
theorem no_even_perfect_triple {r s a b c:ℕ} (hr:r.Prime) (hs:s.Prime) (_hr2:r≠2)
    (_hs2:s≠2) (hrs:r<s) (ha:0<a) (hb:0<b) (hc:0<c):
    row 2 a*row r b*row s c≠sat 2:=by
  intro h
  let U:=r^b*s^c
  let A:=2^(a+1)
  have hU:0<U:=Nat.mul_pos (pow_pos hr.pos _) (pow_pos hs.pos _)
  have hA:4≤A:=by simpa [A] using Nat.pow_le_pow_right (by decide :0<(2:ℕ)) (show 2≤a+1 by omega)
  have hRC:r.Coprime s:=(Nat.coprime_primes hr hs).mpr (ne_of_lt hrs)
  have hSig:sig U=G r (b+1)*G s (c+1):=by unfold U;rw [sigmul ((hRC.pow_left _).pow_right _),gpow hr,gpow hs]
  have hG:G 2 (a+1)=A-1:=by
    have hh:=G_sub_one 2 (a+1) (by decide)
    simpa [A] using hh
  have hRQ:(r:ℚ)≠0:=by exact_mod_cast hr.ne_zero
  have hSQ:(s:ℚ)≠0:=by exact_mod_cast hs.ne_zero
  have hEqQ:(G 2 (a+1):ℚ)*(G r (b+1):ℚ)*(G s (c+1):ℚ)=
      (2:ℚ)^(a+1)*(r:ℚ)^b*(s:ℚ)^c:=by
    unfold row sat at h
    field_simp at h
    rw [pow_succ]
    linear_combination h
  have hEq:(A-1)*sig U=A*U:=by
    rw [←hG,hSig,show A=2^(a+1) by rfl,show U=r^b*s^c by rfl]
    have hh:=show G 2 (a+1)*G r (b+1)*G s (c+1)=2^(a+1)*r^b*s^c by exact_mod_cast hEqQ
    simpa [mul_assoc] using hh
  have hC:(A-1).Coprime A:=by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have hh:=Nat.dvd_sub (Nat.gcd_dvd_right (A-1) A) (Nat.gcd_dvd_left (A-1) A)
    rw [show A-(A-1)=1 by omega] at hh
    exact Nat.dvd_one.mp hh
  have hD:A-1∣U:=hC.dvd_of_dvd_mul_left (by rw [←hEq];exact dvd_mul_right _ _)
  obtain ⟨v,hV⟩:=hD
  have hv0:0<v:=by rw [hV] at hU; by_contra hh;rw [show v=0 by omega,mul_zero] at hU;omega
  have hvDiv:v∣U:=⟨A-1,by rw [hV,mul_comm]⟩
  have hvLt:v<U:=by rw [hV];exact (by omega :v<2*v).trans_le (Nat.mul_le_mul_right v (by omega))
  have hSum:sig U=U+v:=by
    have hh:(A-1)*sig U=(A-1)*(A*v):=by
      calc
        _=A*U:=hEq
        _=_:=by rw [hV];ring
    have hs':sig U=A*v:=Nat.eq_of_mul_eq_mul_left (by omega :0<A-1) hh
    rw [hs',hV]
    calc
      A*v=((A-1)+1)*v:=congrArg (fun z:ℕ=>z*v) (show A=A-1+1 by omega)
      _=_:=by ring
  by_cases hv:v=1
  · have hrD:r∣U:=(dvd_pow_self r hb.ne').trans (dvd_mul_right _ _)
    have hrLt:r<U:=by
      have hh:r≤r^b:=Nat.le_self_pow hb.ne' _
      have hh2:1<s^c:=Nat.one_lt_pow hc.ne' hs.one_lt
      exact hh.trans_lt (by unfold U;have hh:=Nat.mul_lt_mul_of_pos_left hh2 (pow_pos hr.pos b);simpa using hh)
    have hLower:=sigma_three_divisors hU hr.one_lt hrLt hrD
    rw [hSum,hv] at hLower
    have hrN:=hr.two_le
    omega
  · have hLower:=sigma_three_divisors hU (by omega :1<v) hvLt hvDiv
    rw [hSum] at hLower
    omega

#print axioms no_even_perfect_triple
end EvenPerfectTriple
