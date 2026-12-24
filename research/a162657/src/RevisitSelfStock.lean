import RevisitBankTransplant
import RevisitStructural
namespace RevisitSelfStock
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 9000000

/-- Every integer can be bought using its own stock, with a
canonical monotone path ending at its full divisor sum. -/
theorem self_stock (n:ℕ) (hn:0<n):∃k,RevisitCanonicalWalk.Walk true n n (sig n) k:=by
  have hAny:∀n:ℕ,0<n→∃k,RevisitCanonicalWalk.Walk false n n (sig n) k:=by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h1:n=1
      · subst n
        exact ⟨0,by simpa [sig] using (RevisitCanonicalWalk.Walk.start (divOnly:=false) (n:=1))⟩
      obtain ⟨p,hp,hpn⟩:=Nat.exists_prime_and_dvd (show n≠1 from h1)
      obtain ⟨R,hR,hC,hEq⟩:=RevisitDecision.factor_split hn hp
      let d:=v p n
      have hd:0<d:=hp.factorization_pos_of_dvd hn.ne' hpn
      have hPow:1<p^d:=one_lt_pow₀ hp.one_lt hd.ne'
      have hLt:R<n:=by
        calc
          R=1*R:=by simp
          _<p^d*R:=Nat.mul_lt_mul_of_pos_right hPow hR
          _=n:=hEq.symm
      obtain ⟨k,hk⟩:=ih R hLt hR
      have hs:=RevisitStructural.scale hk (p^d)
      have hSig:sig n=G p (d+1)*sig R:=by rw [hEq,sigmul (hC.pow_left _),gpow hp]
      have hRow:(p^d*sig R)*G p (0+d+1)=sig n*p^d*G p (0+1):=by
        simp only [zero_add,show G p 1=1 by simp [G],mul_one]
        rw [hSig];ring
      have hStep:=RevisitCanonicalWalk.Walk.step (e:=0) (R:=R) hs hp hd hR hC (by simp) (dvd_mul_right _ _) hRow (by simp)
      rw [mul_comm R (p^d),←hEq] at hStep
      exact ⟨k+1,hStep⟩
  obtain ⟨k,h⟩:=hAny n hn
  exact RevisitCanonicalWalk.normalize hn h

#print axioms self_stock
end RevisitSelfStock
