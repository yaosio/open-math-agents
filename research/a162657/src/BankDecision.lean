import SCCRankBound
namespace BankDecision
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 7000000

/-- An explicitly finite source-removal step. Testing all positive
divisors would also work; the range here avoids dependence on a
factorization implementation. -/
def valid (K m H:ℕ):Prop :=
  1<H∧H∣m∧H.primeFactors.card≤K∧H.Coprime (m/H)∧H.Coprime (sig (m/H))

instance (K m H:ℕ):Decidable (valid K m H):=by unfold valid;infer_instance

def search (K:ℕ):ℕ→ℕ→Bool
  | 0,m => decide (m=1)
  | fuel+1,m => if m=1 then true else if 0<m then
      (List.range (m+1)).any (fun H=>decide (valid K m H) && search K fuel (m/H))
    else false

theorem sound {K fuel m:ℕ} (h:search K fuel m=true):SCCRankBound.Bank K m:=by
  induction fuel generalizing m with
  | zero=>
    have hm:m=1:=of_decide_eq_true h
    subst m
    exact .empty
  | succ fuel ih =>
    unfold search at h
    split at h
    · rename_i hm;subst m;exact .empty
    split at h
    · obtain ⟨H,hH,hAnd⟩:=List.any_eq_true.mp h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hAnd
      have hv:valid K m H:=hAnd.1
      have hTail:SCCRankBound.Bank K (m/H):=ih hAnd.2
      obtain ⟨h1,hD,hCard,hC,hQ⟩:=hv
      have hForm:H*(m/H)=m:=Nat.mul_div_cancel' hD
      exact hForm ▸ SCCRankBound.Bank.first h1 hCard hTail hC hQ
    · contradiction

theorem complete {K fuel m:ℕ} (hB:SCCRankBound.Bank K m) (hFuel:m≤fuel):search K fuel m=true:=by
  induction fuel generalizing m with
  | zero=>
    have hm:=SCCRankBound.positive hB
    omega
  | succ fuel ih =>
    cases hB with
    | empty => simp [search]
    | @first H T hH hCard hTail hC hQuiet =>
      have hT:=SCCRankBound.positive hTail
      have hM:0<H*T:=Nat.mul_pos (by omega) hT
      have hTlt:T<H*T:=by
        have hh:=Nat.mul_lt_mul_of_pos_right hH hT
        simpa using hh
      have hM1:H*T≠1:=by omega
      have hTailFuel:T≤fuel:=by omega
      have hDiv:H*T/H=T:=Nat.mul_div_cancel_left _ (by omega)
      simp only [search,if_neg hM1,if_pos hM]
      apply List.any_eq_true.mpr
      refine ⟨H,List.mem_range.mpr ?_,?_⟩
      · have hh:=Nat.le_mul_of_pos_right H hT
        omega
      · simp only [Bool.and_eq_true,decide_eq_true_eq]
        refine ⟨⟨hH,dvd_mul_right _ _,hCard,by rwa [hDiv],by rwa [hDiv]⟩,?_⟩
        rw [hDiv]
        exact ih hTail hTailFuel

def bankDecide (K m:ℕ):Bool:=search K m m

theorem bankDecide_iff (K m:ℕ):bankDecide K m=true↔SCCRankBound.Bank K m:=
  ⟨sound,fun h=>complete h le_rfl⟩

#print axioms bankDecide_iff
end BankDecision
