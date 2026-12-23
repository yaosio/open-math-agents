import RankThreePaidBlock
namespace RankThreeBlockSize
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open CyclicBlockWalk RankThreePaidBlock ThreeRowReveal
set_option maxHeartbeats 10000000

def blockCap (F:ℕ):ℕ:=max (RankTwoBlockSize.blockCap F) (cap3 F)

theorem iter_mono_stock {F G:ℕ} (h:F≤G) (i:ℕ):iter F i≤ iter G i:=by
  induction i with
  | zero=>rfl
  | succ i ih=>simp only [iter,next];gcongr

theorem blockCap_mono {F G:ℕ} (h:F≤G):blockCap F≤blockCap G:=by
  unfold blockCap cap3
  exact max_le_max (RankTwoBlockSize.blockCap_mono h) (max_le_max (Nat.pow_le_pow_left (iter_mono_stock h 6) _) le_rfl)

theorem blockCap_pos (F:ℕ):0<blockCap F:=by
  unfold blockCap cap3
  have hh:(672:ℕ)≤max (RankTwoBlockSize.blockCap F) (max ((iter F 6)^3) 672):=(le_max_right _ _).trans (le_max_right _ _)
  omega

theorem sorted_three {S:Finset ℕ} (h:S.card=3):∃p r s:ℕ,p<r∧r<s∧S={p,r,s}:=by
  obtain ⟨x,y,z,hxy,hxz,hyz,hS⟩:=Finset.card_eq_three.mp h
  by_cases h1:x<y
  · by_cases h2:y<z
    · exact ⟨x,y,z,h1,h2,hS⟩
    by_cases h3:x<z
    · exact ⟨x,z,y,h3,by omega,by rw [hS];ext t;simp;tauto⟩
    · exact ⟨z,x,y,by omega,h1,by rw [hS];ext t;simp;tauto⟩
  · by_cases h2:x<z
    · exact ⟨y,x,z,by omega,h2,by rw [hS];ext t;simp;tauto⟩
    by_cases h3:y<z
    · exact ⟨y,z,x,h3,by omega,by rw [hS];ext t;simp;tauto⟩
    · exact ⟨z,y,x,by omega,by omega,by rw [hS];ext t;simp;tauto⟩

/-- Every paid block of rank at most three lies within a uniform
size cap or contains a removable even-perfect pair. -/
theorem size_or_split {F H:ℕ} (hF:0<F) (hH:1<H)
    (hRank:H.primeFactors.card≤3) (hPay:Den H∣F):
    H≤blockCap F ∨
      ∃K J:ℕ,1<K∧0<J∧2∣K∧K.Coprime J∧J.Coprime 2∧J.primeFactors.card≤1∧
        H=K*J∧sig K=2*K:=by
  classical
  by_cases hTwo:H.primeFactors.card≤2
  · rcases RankTwoBlockSize.size_or_perfect hF hH hTwo hPay with h|h
    · exact Or.inl (h.trans (le_max_left _ _))
    · exact Or.inr ⟨H,1,hH,by decide,h.1,Nat.coprime_one_right _,Nat.coprime_one_left _,by simp,by simp,h.2⟩
  have hThree:H.primeFactors.card=3:=by omega
  obtain ⟨p,r,s,hpr,hrs,hS⟩:=sorted_three hThree
  have hpS:p∈H.primeFactors:=by rw [hS];simp
  have hrS:r∈H.primeFactors:=by rw [hS];simp
  have hsS:s∈H.primeFactors:=by rw [hS];simp
  have hp:Nat.Prime p:=(Nat.mem_primeFactors.mp hpS).1
  have hr:Nat.Prime r:=(Nat.mem_primeFactors.mp hrS).1
  have hs:Nat.Prime s:=(Nat.mem_primeFactors.mp hsS).1
  have hH0:0<H:=by omega
  let a:=v p H
  let b:=v r H
  let c:=v s H
  have ha:0<a:=hp.factorization_pos_of_dvd hH0.ne' (Nat.mem_primeFactors.mp hpS).2.1
  have hb:0<b:=hr.factorization_pos_of_dvd hH0.ne' (Nat.mem_primeFactors.mp hrS).2.1
  have hc:0<c:=hs.factorization_pos_of_dvd hH0.ne' (Nat.mem_primeFactors.mp hsS).2.1
  have hN:p∉({r,s}:Finset ℕ):=by simp [ne_of_lt hpr,ne_of_lt (hpr.trans hrs)]
  have hForm:H=p^a*r^b*s^c:=by
    have hh:=Nat.prod_primeFactors_pow_factorization hH0.ne'
    rw [hS,prod_insert hN,prod_pair (ne_of_lt hrs)] at hh
    simpa [a,b,c,v,mul_assoc] using hh
  have hD:H∣F*sig H:=(ResidualPoweredCoupon.paid_iff hH0 hF).mp hPay
  let Z:=F*sig H/H
  have hLedger:Z*H=F*sig H:=Nat.div_mul_cancel hD
  have hZ:0<Z:=lt_trans hF (step_strict hF hH hLedger)
  have hRatio:(Z:ℚ)/F=(sig H:ℚ)/H:=by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    exact_mod_cast (hLedger.trans (Nat.mul_comm F (sig H)))
  rw [ratio_rows hH0,hS,prod_insert hN,prod_pair (ne_of_lt hrs)] at hRatio
  have hEq:(Z:ℚ)/F=row p a*row r b*row s c:=by simpa [a,b,c,v,mul_assoc] using hRatio
  rcases row_bound hF hZ hp hr hs hpr hrs ha hb hc hEq with h|⟨K,J,hK,hJ,hK2,hKJ,hJ2,hJrank,hForm',hPerf⟩
  · exact Or.inl (by rw [hForm];exact h.trans (le_max_right _ _))
  · exact Or.inr ⟨K,J,hK,hJ,hK2,hKJ,hJ2,hJrank.le,hForm.trans hForm',hPerf⟩

#print axioms size_or_split
end RankThreeBlockSize
