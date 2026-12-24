import SmallSmoothCatalogue
import RevisitJointAdjunction
namespace RevisitSerialNineteen37
open Finset ThresholdDeletion DenominatorDeletion Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

private theorem prime11807:(11807:ℕ).Prime:=by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide,?_⟩
  intro m hm hM
  have hs:Nat.sqrt 11807<109:=Nat.sqrt_lt.mpr (by decide)
  have hBound:m<109:=hM.trans_lt hs
  interval_cases m <;> decide
private theorem prime70841:(70841:ℕ).Prime:=by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide,?_⟩
  intro m hm hM
  have hs:Nat.sqrt 70841<267:=Nat.sqrt_lt.mpr (by decide)
  have hBound:m<267:=hM.trans_lt hs
  interval_cases m <;> decide

def q_to_p_m:ℕ:=19^36*37*2^14*3*5*7*31*149*151
theorem q_to_p_sig:sig q_to_p_m=1996259803456338624338232342119203655526835673068783047475200:=by
  unfold q_to_p_m
  rw [sigmul (show (19^36*37*2^14*3*5*7*31*149:ℕ).Coprime (151) by decide),
    sigmul (show (19^36*37*2^14*3*5*7*31:ℕ).Coprime (149) by decide),
    sigmul (show (19^36*37*2^14*3*5*7:ℕ).Coprime (31) by decide),
    sigmul (show (19^36*37*2^14*3*5:ℕ).Coprime (7) by decide),
    sigmul (show (19^36*37*2^14*3:ℕ).Coprime (5) by decide),
    sigmul (show (19^36*37*2^14:ℕ).Coprime (3) by decide),
    sigmul (show (19^36*37:ℕ).Coprime (2^14) by decide),
    sigmul (show (19^36:ℕ).Coprime (37) by decide),
    gpow (by decide : (19:ℕ).Prime),
    sigprime (by decide : (37:ℕ).Prime),
    gpow (by decide : (2:ℕ).Prime),
    sigprime (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    sigprime (by decide : (31:ℕ).Prime),
    sigprime (by decide : (149:ℕ).Prime),
    sigprime (by decide : (151:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem q_to_p_den:Den q_to_p_m=19^34*37:=by
  exact SmallSmoothCatalogue.den_of_exact (by norm_num [q_to_p_m]) (by norm_num :0<433153023098880) (by norm_num [q_to_p_m]:q_to_p_m=433153023098880*(19^34*37)) (by rw [q_to_p_sig] :sig q_to_p_m=433153023098880*4608671063114416333226142242783799550119666540) (by decide)
theorem q_to_p_source_quiet:¬37∣sig (q_to_p_m/37^(1)):=by
  have hM:q_to_p_m/37^(1)=19^36*2^14*3*5*7*31*149*151:=by norm_num [q_to_p_m]
  rw [hM]
  rw [sigmul (show (19^36*2^14*3*5*7*31*149:ℕ).Coprime (151) by decide),
    sigmul (show (19^36*2^14*3*5*7*31:ℕ).Coprime (149) by decide),
    sigmul (show (19^36*2^14*3*5*7:ℕ).Coprime (31) by decide),
    sigmul (show (19^36*2^14*3*5:ℕ).Coprime (7) by decide),
    sigmul (show (19^36*2^14*3:ℕ).Coprime (5) by decide),
    sigmul (show (19^36*2^14:ℕ).Coprime (3) by decide),
    sigmul (show (19^36:ℕ).Coprime (2^14) by decide),
    gpow (by decide : (19:ℕ).Prime),
    gpow (by decide : (2:ℕ).Prime),
    sigprime (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    sigprime (by decide : (31:ℕ).Prime),
    sigprime (by decide : (149:ℕ).Prime),
    sigprime (by decide : (151:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
#print axioms q_to_p_den
#print axioms q_to_p_source_quiet

def p_to_q_m:ℕ:=19^34*37^2*2^8*3*7*13*17*41*67*71*73*701*11807*70841
theorem p_to_q_sig:sig p_to_q_m=1642463527528749687634165503684620709644646464356594753627579578599866368:=by
  unfold p_to_q_m
  rw [sigmul (show (19^34*37^2*2^8*3*7*13*17*41*67*71*73*701*11807:ℕ).Coprime (70841) by decide),
    sigmul (show (19^34*37^2*2^8*3*7*13*17*41*67*71*73*701:ℕ).Coprime (11807) by decide),
    sigmul (show (19^34*37^2*2^8*3*7*13*17*41*67*71*73:ℕ).Coprime (701) by decide),
    sigmul (show (19^34*37^2*2^8*3*7*13*17*41*67*71:ℕ).Coprime (73) by decide),
    sigmul (show (19^34*37^2*2^8*3*7*13*17*41*67:ℕ).Coprime (71) by decide),
    sigmul (show (19^34*37^2*2^8*3*7*13*17*41:ℕ).Coprime (67) by decide),
    sigmul (show (19^34*37^2*2^8*3*7*13*17:ℕ).Coprime (41) by decide),
    sigmul (show (19^34*37^2*2^8*3*7*13:ℕ).Coprime (17) by decide),
    sigmul (show (19^34*37^2*2^8*3*7:ℕ).Coprime (13) by decide),
    sigmul (show (19^34*37^2*2^8*3:ℕ).Coprime (7) by decide),
    sigmul (show (19^34*37^2*2^8:ℕ).Coprime (3) by decide),
    sigmul (show (19^34*37^2:ℕ).Coprime (2^8) by decide),
    sigmul (show (19^34:ℕ).Coprime (37^2) by decide),
    gpow (by decide : (19:ℕ).Prime),
    gpow (by decide : (37:ℕ).Prime),
    gpow (by decide : (2:ℕ).Prime),
    sigprime (by decide : (3:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime),
    sigprime (by decide : (17:ℕ).Prime),
    sigprime (by decide : (41:ℕ).Prime),
    sigprime (by decide : (67:ℕ).Prime),
    sigprime (by decide : (71:ℕ).Prime),
    sigprime (by decide : (73:ℕ).Prime),
    sigprime (by decide : (701:ℕ).Prime),
    sigprime prime11807,
    sigprime prime70841]
  norm_num [G,Finset.sum_range_succ]
theorem p_to_q_den:Den p_to_q_m=19^34*37:=by
  exact SmallSmoothCatalogue.den_of_exact (by norm_num [p_to_q_m]) (by norm_num :0<366974079997341746185261824) (by norm_num [p_to_q_m]:p_to_q_m=366974079997341746185261824*(19^34*37)) (by rw [p_to_q_sig] :sig p_to_q_m=366974079997341746185261824*4475693562718781711015834695869298173450412032) (by decide)
theorem p_to_q_source_quiet:¬19∣sig (p_to_q_m/19^(34)):=by
  have hM:p_to_q_m/19^(34)=37^2*2^8*3*7*13*17*41*67*71*73*701*11807*70841:=by norm_num [p_to_q_m]
  rw [hM]
  rw [sigmul (show (37^2*2^8*3*7*13*17*41*67*71*73*701*11807:ℕ).Coprime (70841) by decide),
    sigmul (show (37^2*2^8*3*7*13*17*41*67*71*73*701:ℕ).Coprime (11807) by decide),
    sigmul (show (37^2*2^8*3*7*13*17*41*67*71*73:ℕ).Coprime (701) by decide),
    sigmul (show (37^2*2^8*3*7*13*17*41*67*71:ℕ).Coprime (73) by decide),
    sigmul (show (37^2*2^8*3*7*13*17*41*67:ℕ).Coprime (71) by decide),
    sigmul (show (37^2*2^8*3*7*13*17*41:ℕ).Coprime (67) by decide),
    sigmul (show (37^2*2^8*3*7*13*17:ℕ).Coprime (41) by decide),
    sigmul (show (37^2*2^8*3*7*13:ℕ).Coprime (17) by decide),
    sigmul (show (37^2*2^8*3*7:ℕ).Coprime (13) by decide),
    sigmul (show (37^2*2^8*3:ℕ).Coprime (7) by decide),
    sigmul (show (37^2*2^8:ℕ).Coprime (3) by decide),
    sigmul (show (37^2:ℕ).Coprime (2^8) by decide),
    gpow (by decide : (37:ℕ).Prime),
    gpow (by decide : (2:ℕ).Prime),
    sigprime (by decide : (3:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime),
    sigprime (by decide : (17:ℕ).Prime),
    sigprime (by decide : (41:ℕ).Prime),
    sigprime (by decide : (67:ℕ).Prime),
    sigprime (by decide : (71:ℕ).Prime),
    sigprime (by decide : (73:ℕ).Prime),
    sigprime (by decide : (701:ℕ).Prime),
    sigprime prime11807,
    sigprime prime70841]
  norm_num [G,Finset.sum_range_succ]
#print axioms p_to_q_den
#print axioms p_to_q_source_quiet

/-- Odd length at 911 supplies neither 19 nor 37: the
geometric return gates have orders 2 and 12. A finite
remainder argument suffices here. -/
theorem odd_quiet911 (L:ℕ) (hOdd:¬2∣L) (r:ℕ) (hr:r=19∨r=37):
    v r (G 911 L)=0:=by
  have hPrime:r.Prime:=by rcases hr with rfl|rfl <;> decide
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hDiv
  have h12:r∣G 911 12:=by rcases hr with rfl|rfl <;> norm_num [G,Finset.sum_range_succ]
  have hRep:12*(L/12)+L%12=L:=Nat.div_add_mod L 12
  have hPeriod:r∣G 911 (12*(L/12)):=by rw [G_times];exact h12.trans (dvd_mul_right _ _)
  have hEq:G 911 L=G 911 (L%12)+911^(L%12)*G 911 (12*(L/12)):=by
    rw [←Gadd,add_comm (L%12),hRep]
  rw [hEq] at hDiv
  have hPart:r∣911^(L%12)*G 911 (12*(L/12)):=hPeriod.trans (dvd_mul_left _ _)
  have hSmall:=Nat.dvd_sub hDiv hPart
  rw [Nat.add_sub_cancel] at hSmall
  have hLt:L%12<12:=Nat.mod_lt _ (by decide)
  have hMod:L%12%2=1:=by
    have hL:L%2=1:=by
      by_contra! hNo
      have hh:=Nat.mod_lt L (by decide:0<2)
      exact hOdd (Nat.dvd_of_mod_eq_zero (by omega))
    rw [Nat.mod_mod_of_dvd L (by decide:2∣12),hL]
  have hCases:L%12=1∨L%12=3∨L%12=5∨L%12=7∨L%12=9∨L%12=11:=by omega
  rcases hr with rfl|rfl <;> rcases hCases with h|h|h|h|h|h <;> norm_num [h,G,Finset.sum_range_succ] at hSmall

private def Q (i:Bool):Finset ℕ:=if i then {19,37,2,3,7,13,17,41,67,71,73,701,11807,70841} else {19,37,2,3,5,7,31,149,151}
private def A (i:Bool) (r:ℕ):ℕ:=if r=19 then (if i then 34 else 36) else if r=37 then (if i then 2 else 1) else if r=2 then (if i then 8 else 14) else 1
private def T:Finset ℕ:={19,37}
private def t (r:ℕ):ℕ:=if r=19 then 34 else 1

private theorem Qprime (i:Bool):PrimeSet (Q i):=by
  intro r hr
  cases i <;> simp [Q] at hr
  · rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime11807 | exact prime70841 | decide

private theorem Qpow (i:Bool):PowProd (Q i) (A i)=if i then p_to_q_m else q_to_p_m:=by
  cases i <;> norm_num [PowProd,Q,A,p_to_q_m,q_to_p_m,Finset.prod_insert]

private theorem Tpow:PowProd T t=19^34*37:=by norm_num [PowProd,T,t,Finset.prod_insert]

private theorem ext_credit (i:Bool):loss (weight (A i)) (Q i) 911=if i then 1 else 0:=by
  have hCredit:v 911 (sig (PowProd (Q i) (A i)))=loss (weight (A i)) (Q i) 911:=by
    rw [sigma_product (Qprime i)]
    unfold v
    rw [Nat.factorization_prod_apply (fun r _=>(Gpos r _ (by omega)).ne')]
    rfl
  rw [←hCredit,Qpow]
  cases i
  · simp only [Bool.false_eq_true,if_false]
    rw [q_to_p_sig]
    exact Nat.factorization_eq_zero_of_not_dvd (by decide)
  · simp only [if_true]
    rw [p_to_q_sig]
    rw [show (1642463527528749687634165503684620709644646464356594753627579578599866368:ℕ)=911*1802923740426728526491948961234490350872279324211410267428737188364288 by decide,
      v_mul (by decide:0<(911:ℕ)) (by decide:0<(1802923740426728526491948961234490350872279324211410267428737188364288:ℕ)),
      show v 911 911=1 from (by decide:(911:ℕ).Prime).factorization_self,
      show v 911 1802923740426728526491948961234490350872279324211410267428737188364288=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]

/-- The two opposite serial witnesses jointly yield an
unrestricted 911 exponent over an independent target grid
through 19^34 * 37. The periods preserve both original
witness graphs and their differing 911 credits. -/
theorem triple_serial_grid:
    ∃P Q:ℕ,0<P∧0<Q∧∀a b c:ℕ,∃m:ℕ,0<m∧Den m=19^(34+P*a)*37^(1+Q*b)*911^c:=by
  have hSub:∀i:Bool,T⊆Q i:=by intro i r hr;cases i <;> simp [T,Q] at hr ⊢ <;> rcases hr with rfl|rfl <;> simp
  have hD:∀i:Bool,Den (PowProd (Q i) (A i))=PowProd T t:=by
    intro i
    rw [Qpow,Tpow]
    cases i
    · exact q_to_p_den
    · exact p_to_q_den
  have hMenu:∀b:ℕ,∃i:Bool,i∈(Finset.univ:Finset Bool)∧∀r∈T,
      v r (G 911 (b+loss (weight (A i)) (Q i) 911+1))=0:=by
    intro b
    by_cases hb:2∣b+1
    · refine ⟨true,by simp,?_⟩
      intro r hr
      rw [ext_credit]
      change v r (G 911 (b+1+1))=0
      apply odd_quiet911
      · intro h
        have hh:=Nat.dvd_sub h hb
        rw [show b+1+1-(b+1)=1 by omega] at hh
        exact (by decide:¬(2:ℕ)∣1) hh
      · simpa [T] using hr
    · refine ⟨false,by simp,?_⟩
      intro r hr
      rw [ext_credit]
      change v r (G 911 (b+1))=0
      exact odd_quiet911 _ hb r (by simpa [T] using hr)

  obtain ⟨P,hP,hGrid⟩:=RevisitJointAdjunction.universal_axis (Finset.univ:Finset Bool) Q T A t
    (fun i _=>Qprime i) (fun i _=>hSub i) (by intro p hp; simp [T] at hp;rcases hp with rfl|rfl <;> decide)
    (fun i _=>hD i) (q:=911) (by decide) (by intro i _;cases i <;> decide) (fun b=>by obtain ⟨i,hr,hQ⟩:=hMenu b;exact ⟨i,by simp,hQ⟩)
  refine ⟨P 19,P 37,hP 19 (by simp [T]),hP 37 (by simp [T]),?_⟩
  intro a b c
  let k :=fun r=>if r=19 then a else b
  obtain ⟨m,hm,hEq⟩:=hGrid k c
  refine ⟨m,hm,?_⟩
  simpa [T,t,k,PowProd,Finset.prod_insert] using hEq

#print axioms odd_quiet911
#print axioms ext_credit
#print axioms triple_serial_grid
end RevisitSerialNineteen37