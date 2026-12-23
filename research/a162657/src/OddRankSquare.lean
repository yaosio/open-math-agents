import UniversalBinaryShift
namespace OddRankSquare
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 10000000

theorem odd_count {S:Finset ℕ} {r:ℕ} (hr:Odd r) (hr3:3≤r) (hS:∀s∈S,Odd s∧3≤s∧s<r):
    2*S.card+3≤r:=by
  classical
  have hinj:Set.InjOn (fun s:ℕ=>s/2) S:=by
    intro a ha b hb he
    change a/2=b/2 at he
    have haO:=Nat.odd_iff.mp (hS a ha).1
    have hbO:=Nat.odd_iff.mp (hS b hb).1
    have hA:=Nat.mod_add_div a 2
    have hB:=Nat.mod_add_div b 2
    omega
  have hSub:S.image (fun s:ℕ=>s/2)⊆Icc 1 (r/2-1):=by
    intro t ht
    obtain ⟨s,hs,rfl⟩:=mem_image.mp ht
    have hSO:=Nat.odd_iff.mp (hS s hs).1
    have hRO:=Nat.odd_iff.mp hr
    have h1:3≤s:=(hS s hs).2.1
    have h2:s<r:=(hS s hs).2.2
    have hA:=Nat.mod_add_div s 2
    have hB:=Nat.mod_add_div r 2
    rw [mem_Icc]
    omega
  have hCard:=card_le_card hSub
  rw [card_image_of_injOn hinj,Nat.card_Icc] at hCard
  have hO:=Nat.odd_iff.mp hr
  have hR:=Nat.mod_add_div r 2
  omega

/-- Every odd support of k distinct primes has squared abundancy
at most 2k+1, with no restriction on the exponents. -/
theorem odd_square_bound {S:Finset ℕ} (hS:PrimeSet S) (hOdd:∀s∈S,s≠2)
    (a:ℕ→ℕ):sig (PowProd S a)^2≤(2*S.card+1)*(PowProd S a)^2:=by
  classical
  induction S using Finset.induction_on_max with
  | empty=>simp [PowProd,sig]
  | insert r S hlt ih=>
    have hrS:r∉S:=fun h=>lt_irrefl r (hlt r h)
    have hr:=hS r (mem_insert_self _ _)
    have hr3:3≤r:=by have :=hr.two_le;have :=hOdd r (mem_insert_self _ _);omega
    have hSO:∀s∈S,Odd s∧3≤s∧s<r:=by
      intro s hs
      have hp:=hS s (mem_insert_of_mem hs)
      have hne:=hOdd s (mem_insert_of_mem hs)
      exact ⟨hp.odd_of_ne_two hne,by have:=hp.two_le;omega,hlt s hs⟩
    have hk:=odd_count (hr.odd_of_ne_two (by omega)) hr3 hSO
    have hI:=ih (fun s hs=>hS s (mem_insert_of_mem hs)) (fun s hs=>hOdd s (mem_insert_of_mem hs))
    have hC:r.Coprime (PowProd S a):=by
      unfold PowProd
      exact Nat.Coprime.prod_right fun s hs=>((Nat.coprime_primes hr (hS s (mem_insert_of_mem hs))).mpr (fun he=>hrS (he ▸ hs))).pow_right _
    have hG:(r-1)*G r (a r+1)≤r*r^a r:=by
      have hh:=G_sub_one r (a r+1) (by omega)
      rw [pow_succ,mul_comm (r^a r) r] at hh
      omega
    have hSq:(2*S.card+1)*r^2≤(2*S.card+3)*(r-1)^2:=by
      have hR:r-1+1=r:=by omega
      have hK:2*S.card+1≤r-2:=by omega
      -- use integer casts and the elementary identity for the difference
      have hK':(2*(S.card:ℤ)+1)≤(r:ℤ)-2:=by omega
      have hR':(r:ℤ)≥3:=by exact_mod_cast hr3
      have hMul:=mul_le_mul_of_nonneg_right hK' (show 0≤2*(r:ℤ)-1 by omega)
      have hh:(2*(S.card:ℤ)+1)*(r:ℤ)^2≤(2*(S.card:ℤ)+3)*((r:ℤ)-1)^2:=by nlinarith only [hMul,hR']
      have hr1:((r-1:ℕ):ℤ)=(r:ℤ)-1:=by omega
      rw [←hr1] at hh
      exact_mod_cast hh
    have hProd:PowProd (insert r S) a=r^a r*PowProd S a:=by simp [PowProd,hrS]
    rw [hProd,sigmul (hC.pow_left _),gpow hr,card_insert_of_notMem hrS,mul_pow,mul_pow]
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega :0<r-1) 2)
    have hG2:=Nat.pow_le_pow_left hG 2
    rw [mul_pow,mul_pow] at hG2
    calc
      _=((r-1)^2*G r (a r+1)^2)*sig (PowProd S a)^2:=by ring
      _≤(r^2*(r^a r)^2)*((2*S.card+1)*(PowProd S a)^2):=Nat.mul_le_mul hG2 hI
      _=((2*S.card+1)*r^2)*((r^a r)^2*(PowProd S a)^2):=by ring
      _≤((2*S.card+3)*(r-1)^2)*((r^a r)^2*(PowProd S a)^2):=Nat.mul_le_mul_right _ hSq
      _=_:=by ring
#print axioms odd_square_bound
end OddRankSquare
