import PrimitiveLayerSupply
namespace TernaryReserve
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 10000000
-- The collecting and funding lemmas are from historical NeutralDonorSupply.
/-- Collect usable odd primes paid by an actual row. Each supplies a
factor 2, and the product is neutral at the paying prime. The receiving
prime's charge is deliberately unrestricted. -/
theorem collect {p q F M : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hF : 0<F) (S : Finset ℕ)
    (hS : ∀ r∈S,r.Prime ∧ r≠2 ∧ r≠p ∧ r≠q ∧ ¬r∣M ∧ r∣F ∧ ¬q∣r+1) :
    ∃ R : ℕ,0<R ∧ R.Coprime (p*q) ∧ R.Coprime 2 ∧ R.Coprime M ∧
      R∣F ∧ v q (sig R)=0 ∧ 2^S.card∣sig R := by
  classical
  let R := ∏ r∈S,r
  have hR : 0<R := Finset.prod_pos (fun r hr=>(hS r hr).1.pos)
  have hCp : R.Coprime (p*q) := by
    apply Nat.Coprime.prod_left
    intro r hr
    exact ((Nat.coprime_primes (hS r hr).1 hp).mpr (hS r hr).2.2.1).mul_right
      ((Nat.coprime_primes (hS r hr).1 hq).mpr (hS r hr).2.2.2.1)
  have h2 : R.Coprime 2 := by
    apply Nat.Coprime.prod_left
    intro r hr
    exact (Nat.coprime_primes (hS r hr).1 Nat.prime_two).mpr (hS r hr).2.1
  have hCM : R.Coprime M := by
    apply Nat.Coprime.prod_left
    intro r hr
    exact (hS r hr).1.coprime_iff_not_dvd.mpr (hS r hr).2.2.2.2.1
  have hSub : S⊆F.primeFactors := by
    intro r hr
    exact Nat.mem_primeFactors.mpr ⟨(hS r hr).1,(hS r hr).2.2.2.2.2.1,hF.ne'⟩
  have hPay : R∣F :=
    (Finset.prod_dvd_prod_of_subset S F.primeFactors _ hSub).trans (Nat.prod_primeFactors_dvd _)
  have hSigma : sig R=∏ r∈S,(r+1) := by
    unfold R
    rw [ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
    · exact Finset.prod_congr rfl (fun r hr=>sigprime (hS r hr).1)
    · intro r hr s hs hne
      exact (Nat.coprime_primes (hS r hr).1 (hS s hs).1).mpr hne
  have hQ : v q (sig R)=0 := by
    rw [hSigma]
    unfold v
    rw [Nat.factorization_prod_apply (fun r _=>Nat.succ_ne_zero r)]
    exact Finset.sum_eq_zero (fun r hr=>Nat.factorization_eq_zero_of_not_dvd (hS r hr).2.2.2.2.2.2)
  have hPow : 2^S.card∣sig R := by
    rw [hSigma,←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro r hr
    have hh := Nat.odd_iff.mp ((hS r hr).1.odd_of_ne_two (hS r hr).2.1)
    exact Nat.dvd_of_mod_eq_zero (by omega)
  exact ⟨R,hR,hCp,h2,hCM,hPay,hQ,hPow⟩

/-- A primitive order larger than one divides the row whenever its order
divides the row length. -/
theorem order_funds {q r B T : ℕ} (hq : 1<q) (hr : r.Prime)
    (hT : 1<T) (hOrder : orderOf (q:ZMod r)=T) (hB : T∣B) :
    r∣G q B := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hOne : (q:ZMod r)^B=1 := orderOf_dvd_iff_pow_eq_one.mp (hOrder.symm ▸ hB)
  have hNZ : (q:ZMod r)≠1 := by
    intro h
    rw [h,orderOf_one] at hOrder
    omega
  have hG := G_sub_one q B hq.le
  have he : (q-1)*G q B+1=q^B := by
    have hPos : 0<q^B := pow_pos (by omega) _
    omega
  have hCast := congrArg (fun n : ℕ=>(n:ZMod r)) he
  push_cast [Nat.cast_sub (by omega : 1≤q)] at hCast
  rw [hOne] at hCast
  have hz : ((q:ZMod r)-1)*(G q B:ZMod r)=0 := by linear_combination hCast
  exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hNZ))

/-- E+1 ternary negative layers, with at most one spoiled by the other
target p, give E units of binary reserve paid by the source q.
The reserve is q-neutral; its p-credit is unrestricted. -/
theorem reserve {p q B E:ℕ} (hp:p.Prime) (hq:q.Prime) (hq4:q%4=3)
    (hB:0<B) (hLayer:2*3^(E+1)∣B):
    ∃R:ℕ,0<R ∧ R.Coprime (p*q) ∧ R.Coprime 2 ∧
      R∣G q B ∧ v q (sig R)=0 ∧ 2^E∣sig R:=by
  classical
  have hq3:3≤q:=by omega
  have hqo:Odd q:=Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hq4)
  let r:=fun i:ℕ=>Classical.choose (PrimitiveLayerSupply.primitive_double_prime_power hq3 hqo Nat.prime_three (by decide :Odd 3) i)
  have hR (i:ℕ):(r i).Prime∧r i≠2∧r i≠q∧orderOf (q:ZMod (r i))=2*3^(i+1):=
    Classical.choose_spec (PrimitiveLayerSupply.primitive_double_prime_power hq3 hqo Nat.prime_three (by decide :Odd 3) i)
  have hInj:Set.InjOn r (range (E+1):Finset ℕ):=by
    intro i hi j hj h
    have h1:=(hR i).2.2.2
    have h2:=(hR j).2.2.2
    rw [h] at h1
    have hPow:3^(i+1)=3^(j+1):=by omega
    have hh: i+1=j+1:= (Nat.pow_right_injective (by decide :1<3)) hPow
    omega
  let S:=(range (E+1)).image r
  let V:=S.erase p
  have hCard:S.card=E+1:=by
    unfold S
    rw [card_image_of_injOn hInj,card_range]
  have hV:E≤V.card:=by
    unfold V
    by_cases h:p∈S
    · rw [card_erase_of_mem h,hCard];omega
    · rw [erase_eq_of_notMem h,hCard];omega
  obtain ⟨R,hR0,hRC,hR2,_,hPay,hQ,hP⟩:=collect (M:=1) hp hq (Gpos q B hB) V
    (by
      intro s hs
      have hsp:s≠p:=(mem_erase.mp hs).1
      have hsS:s∈S:=(mem_erase.mp hs).2
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hsS
      have hi':i+1≤E+1:=by have hh:=mem_range.mp hi;omega
      have hr:=hR i
      have hDiv:2*3^(i+1)∣B:=(Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 hi')).trans hLayer
      have hPay:=order_funds hq.one_lt hr.1 (by have:=pow_pos (by decide :0<3) (i+1);omega) hr.2.2.2 hDiv
      have hNeu:=TernaryNeutralSupply.neutral_of_order_twice_odd hq hr.1 hq4 hr.2.1 hr.2.2.1.symm
        ((by decide :Odd 3).pow (n:=i+1)) hr.2.2.2
      exact ⟨hr.1,hr.2.1,hsp,hr.2.2.1,hr.1.not_dvd_one,hPay,hNeu⟩)
  exact ⟨R,hR0,hRC,hR2,hPay,hQ,(pow_dvd_pow 2 hV).trans hP⟩
#print axioms reserve
end TernaryReserve
