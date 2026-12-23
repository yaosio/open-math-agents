import LucasOrderCert
namespace FastModPower
set_option maxHeartbeats 1200000
/-- Binary modular exponentiation: multiplication is always reduced
modulo m, so the actual enormous power is never evaluated. -/
def mpow (b n m : ℕ) : ℕ :=
  if n=0 then 1%m else
    let z:=mpow b (n/2) m
    if n%2=0 then (z*z)%m else (z*z*(b%m))%m
termination_by n
decreasing_by omega

theorem mpow_eq (b n m : ℕ) : mpow b n m=b^n%m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n;rw [mpow];simp
    · rw [mpow,if_neg hn,ih (n/2) (by omega)]
      have he : n=n/2*2+n%2 := by have := Nat.mod_add_div n 2;omega
      by_cases h0 : n%2=0
      · rw [if_pos h0,←Nat.mul_mod]
        have hx : n=n/2*2 := by omega
        rw [show b^(n/2)*b^(n/2)=b^(n/2*2) by rw [pow_mul,pow_two],←hx]
      · rw [if_neg h0]
        have h1 : n%2=1 := by have := Nat.mod_lt n (by decide : 0<2);omega
        have hx : n=n/2*2+1 := by omega
        calc
          _ = ((b^(n/2)*b^(n/2))*b)%m := by
            have hmul := (Nat.mul_mod (b^(n/2)) (b^(n/2)) m).symm
            exact ((Nat.mul_mod ((b^(n/2)%m)*(b^(n/2)%m)) (b%m) m).trans
              (by rw [Nat.mod_mod,hmul])).trans (Nat.mul_mod _ _ _).symm
          _ = _ := by
            rw [←pow_two,←pow_mul,←pow_succ,←hx]


/-- Prime testing uses only logarithmic-length electrical modular
arithmetic, plus a checked factorization of n-1. -/
theorem prime_from_binary_order {n g : ℕ} (hn : 2≤n) (hc : g.Coprime n)
    (hRet : mpow g (n-1) n=1)
    (hNo : ∀ q : ℕ,q.Prime→q∣n-1→mpow g ((n-1)/q) n≠1) :
    n.Prime := by
  apply LucasOrderCert.prime_from_order_cert hn hc
  · rwa [mpow_eq] at hRet
  · intro q hq hd
    have hh:=hNo q hq hd
    rwa [mpow_eq] at hh

#print axioms mpow_eq
#print axioms prime_from_binary_order
end FastModPower
