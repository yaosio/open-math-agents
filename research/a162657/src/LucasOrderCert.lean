import ChargeArithmetic
namespace LucasOrderCert
open Phase19 ChargeArithmetic Finset
set_option maxHeartbeats 1200000

/-- A deterministic order certificate for large helper primes. The
modular exponentiations may be checked by repeated squaring. -/
theorem prime_from_order_cert {n g : ℕ} (hn : 2≤n) (hc : g.Coprime n)
    (hReturn : g^(n-1)%n=1)
    (hNo : ∀ q : ℕ,q.Prime→q∣n-1→g^((n-1)/q)%n≠1) :
    n.Prime := by
  have hN : 1<n := by omega
  let x : ZMod n := g
  have hMod (k : ℕ) : x^k=1 ↔ g^k%n=1 := by
    unfold x
    rw [←Nat.cast_pow,←Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ n).trans
      (by change (g^k)%n=1%n ↔ _;rw [Nat.mod_eq_of_lt hN])
  have hRet : x^(n-1)=1 := (hMod _).mpr hReturn
  have hD : orderOf x∣n-1 := orderOf_dvd_of_pow_eq_one hRet
  have hO : orderOf x=n-1 := by
    obtain ⟨k,hk⟩:=hD
    have hkpos : 0<k := by by_contra! h;rw [show k=0 by omega,mul_zero] at hk;omega
    by_cases he : k=1
    · simpa [he] using hk.symm
    · obtain ⟨q,hq,hqk⟩:=Nat.exists_prime_and_dvd (by omega : k≠1)
      obtain ⟨j,hj⟩:=hqk
      have hEq : n-1=q*(orderOf x*j) := by rw [hk,hj];ring
      have hd : q∣n-1 := ⟨_,hEq⟩
      have hDiv : (n-1)/q=orderOf x*j := by rw [hEq,Nat.mul_div_cancel_left _ hq.pos]
      have hPow : x^((n-1)/q)=1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hDiv];exact dvd_mul_right _ _)
      exact False.elim (hNo q hq hd ((hMod _).mp hPow))
  have hTot : x^n.totient=1 := by
    apply (hMod _).mpr
    have h := Nat.ModEq.pow_totient hc
    change g^n.totient%n=1%n at h
    simpa [Nat.mod_eq_of_lt hN] using h
  have hDiv := orderOf_dvd_of_pow_eq_one hTot
  rw [hO] at hDiv
  have hLe := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hDiv
  have hLt : n.totient<n := Nat.totient_lt n (by omega)
  exact (Nat.totient_eq_iff_prime (by omega)).mp (by omega)

#print axioms prime_from_order_cert
end LucasOrderCert
