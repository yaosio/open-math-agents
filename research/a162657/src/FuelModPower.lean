import FastModPower
namespace FuelModPower
open FastModPower
set_option maxHeartbeats 1400000

def mpowFuel (b m : ℕ) : ℕ→ℕ→ℕ
  | 0,n=>if n=0 then 1%m else 0
  | f+1,n=>if n=0 then 1%m else
    let z:=mpowFuel b m f (n/2)
    if n%2=0 then (z*z)%m else (z*z*(b%m))%m

theorem fuel_eq (b m f n : ℕ) (h : n<2^f) :
    mpowFuel b m f n=mpow b n m := by
  induction f generalizing n with
  | zero =>
    have hn : n=0 := by simp at h;omega
    subst n
    rw [mpowFuel,mpow];simp
  | succ f ih =>
    by_cases hn : n=0
    · subst n;rw [mpowFuel,mpow];simp
    · have hsmall : n/2<2^f := by rw [pow_succ] at h;omega
      rw [mpowFuel,mpow,if_neg hn,if_neg hn,ih (n/2) hsmall]

theorem prime_from_fuel_order {n g f : ℕ} (hn : 2≤n) (hc : g.Coprime n) (hf : n<2^f)
    (hRet : mpowFuel g n f (n-1)=1)
    (hNo : ∀ q : ℕ,q.Prime→q∣n-1→mpowFuel g n f ((n-1)/q)≠1) :
    n.Prime := by
  apply prime_from_binary_order hn hc
  · rwa [fuel_eq g n f (n-1) (by omega)] at hRet
  · intro q hq hd
    have hLe : (n-1)/q≤n-1 := Nat.div_le_self _ _
    have hh:=hNo q hq hd
    rwa [fuel_eq g n f ((n-1)/q) (by omega)] at hh

#print axioms fuel_eq
#print axioms prime_from_fuel_order
end FuelModPower
