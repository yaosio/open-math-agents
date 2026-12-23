import OddRankSquare
namespace WheelRankCube
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 10000000

theorem wheel6 {r:ℕ} (hr:r.Prime) (h5:5≤r):r%6=1∨r%6=5:=by
  have hO:=Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have h3:¬3∣r:=by
    intro h
    have hh:3=r:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h
    omega
  have h3':r%3≠0:=fun h=>h3 (Nat.dvd_of_mod_eq_zero h)
  have hMod:=Nat.mod_lt r (by decide :0<6)
  have hEq:=Nat.mod_add_div r 6
  have hEq2:=Nat.mod_add_div r 2
  have hEq3:=Nat.mod_add_div r 3
  omega

theorem wheel_inj {r s:ℕ} (hr:r%6=1∨r%6=5) (hs:s%6=1∨s%6=5)
    (h:r/3=s/3):r=s:=by
  have hR:=Nat.mod_add_div r 6
  have hS:=Nat.mod_add_div s 6
  have hR3:=Nat.mod_add_div r 3
  have hS3:=Nat.mod_add_div s 3
  omega

theorem wheel_count {S:Finset ℕ} {r:ℕ} (hr:r.Prime) (hr5:5≤r)
    (hS:∀s∈S,s.Prime∧5≤s∧s<r):3*S.card+3≤r:=by
  classical
  have hRO:=wheel6 hr hr5
  have hInj:Set.InjOn (fun s:ℕ=>s/3) S:=by
    intro a ha b hb he
    exact wheel_inj (wheel6 (hS a ha).1 (hS a ha).2.1)
      (wheel6 (hS b hb).1 (hS b hb).2.1) he
  have hSub:S.image (fun s:ℕ=>s/3)⊆Icc 1 (r/3-1):=by
    intro t ht
    obtain ⟨s,hs,rfl⟩:=mem_image.mp ht
    have hlt:s<r:=(hS s hs).2.2
    have hS5:5≤s:=(hS s hs).2.1
    have hSO:=wheel6 (hS s hs).1 hS5
    have hLe:s/3≤r/3:=Nat.div_le_div_right hlt.le
    have hNe:s/3≠r/3:=fun h=> (ne_of_lt hlt) (wheel_inj hSO hRO h)
    rw [mem_Icc]
    omega
  have hCard:=card_le_card hSub
  rw [card_image_of_injOn hInj,Nat.card_Icc] at hCard
  have hR:=Nat.mod_add_div r 3
  omega

theorem cube_ratio {k r:ℕ} (hk:0<k) (hR:3*k+3≤r):
    k*r^3≤(k+1)*(r-1)^3:=by
  have hR':3*(k:ℤ)+3≤(r:ℤ):=by exact_mod_cast hR
  have hK:0<(k:ℤ):=by exact_mod_cast hk
  let t:ℤ:=(r:ℤ)-1
  have ht:3*(k:ℤ)+2≤t:=by unfold t;omega
  have ht0:0≤t:=by omega
  have hM:=mul_le_mul_of_nonneg_right (show 3*(k:ℤ)≤t-1 by omega)
    (show 0≤3*t^2+3*t+1 by positivity)
  have hh:(k:ℤ)*(t+1)^3≤((k:ℤ)+1)*t^3:=by nlinarith only [hM,ht,hK]
  have ht1:t+1=(r:ℤ):=by unfold t;ring
  have ht2:t=((r-1:ℕ):ℤ):=by unfold t;omega
  rw [ht1,ht2] at hh
  exact_mod_cast hh

/-- Any finite set of primes >=5 has cubed abundancy at most twice
its rank (use max 1 rank to handle empty products). -/
theorem cube_bound {S:Finset ℕ} (hS:PrimeSet S) (h5:∀s∈S,5≤s) (a:ℕ→ℕ):
    sig (PowProd S a)^3≤2*(max 1 S.card)*(PowProd S a)^3:=by
  classical
  induction S using Finset.induction_on_max with
  | empty=>simp [PowProd,sig]
  | insert r S hlt ih=>
    have hrS:r∉S:=fun h=>lt_irrefl r (hlt r h)
    have hr:=hS r (mem_insert_self _ _)
    have hr5:=h5 r (mem_insert_self _ _)
    have hI:=ih (fun s hs=>hS s (mem_insert_of_mem hs)) (fun s hs=>h5 s (mem_insert_of_mem hs))
    have hC:r.Coprime (PowProd S a):=by
      unfold PowProd
      exact Nat.Coprime.prod_right fun s hs=>((Nat.coprime_primes hr (hS s (mem_insert_of_mem hs))).mpr (fun he=>hrS (he ▸ hs))).pow_right _
    have hG:(r-1)*G r (a r+1)≤r*r^a r:=by
      have hh:=G_sub_one r (a r+1) (by omega)
      rw [pow_succ,mul_comm (r^a r) r] at hh
      omega
    have hProd:PowProd (insert r S) a=r^a r*PowProd S a:=by simp [PowProd,hrS]
    rw [hProd,sigmul (hC.pow_left _),gpow hr,card_insert_of_notMem hrS,mul_pow,mul_pow]
    by_cases hEmpty:S=∅
    · subst S
      simp [PowProd,sig] at *
      have hGr:4*G r (a r+1)≤5*r^a r:=by
        have hh:4*r≤5*(r-1):=by omega
        apply Nat.le_of_mul_le_mul_left _ (by omega :0<r-1)
        calc
          _=4*((r-1)*G r (a r+1)):=by ring
          _≤4*(r*r^a r):=Nat.mul_le_mul_left _ hG
          _=(4*r)*r^a r:=by ring
          _≤(5*(r-1))*r^a r:=Nat.mul_le_mul_right _ hh
          _=_:=by ring
      have hSq:=Nat.pow_le_pow_left hGr 3
      rw [mul_pow,mul_pow] at hSq
      norm_num at hSq
      omega
    · have hk:0<S.card:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
      have hR:=wheel_count hr hr5 (fun s hs=>⟨hS s (mem_insert_of_mem hs),h5 s (mem_insert_of_mem hs),hlt s hs⟩)
      have hSq:=cube_ratio hk hR
      rw [max_eq_right (by omega :1≤S.card)] at hI
      rw [max_eq_right (by omega :1≤S.card+1)]
      apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega :0<r-1) 3)
      have hG3:=Nat.pow_le_pow_left hG 3
      rw [mul_pow,mul_pow] at hG3
      calc
        _=((r-1)^3*G r (a r+1)^3)*sig (PowProd S a)^3:=by ring
        _≤(r^3*(r^a r)^3)*(2*S.card*(PowProd S a)^3):=Nat.mul_le_mul hG3 hI
        _=(S.card*r^3)*(2*(r^a r)^3*(PowProd S a)^3):=by ring
        _≤((S.card+1)*(r-1)^3)*(2*(r^a r)^3*(PowProd S a)^3):=Nat.mul_le_mul_right _ hSq
        _=_:=by ring
#print axioms cube_bound
end WheelRankCube
