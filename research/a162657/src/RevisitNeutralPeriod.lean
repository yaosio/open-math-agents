import RevisitConflict
namespace RevisitNeutralPeriod
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 9000000

theorem valuation_balance {r p e d Z W:ℕ} (hp:p.Prime) (hZ:0<Z) (hW:0<W)
    (hEq:Z*G p (e+d+1)=W*p^d*G p (e+1)):
    v r Z+v r (G p (e+d+1))=v r W+(if r=p then d else 0)+v r (G p (e+1)):=by
  have hh:=congrArg (v r) hEq
  rw [v_mul hZ (Gpos _ _ (by omega)),v_mul (Nat.mul_pos hW (pow_pos hp.pos _)) (Gpos _ _ (by omega)),
    v_mul hW (pow_pos hp.pos _),v_qpow hp] at hh
  exact hh

/-- When an external prime is already cleared, it stays cleared
iff the changed row's valuation at that prime is exactly unchanged. -/
theorem clear_row_iff {r p e d Z W:ℕ} (hr:r.Prime) (hp:p.Prime) (hne:r≠p)
    (hZ:0<Z) (hW:0<W) (hNo:¬r∣Z)
    (hEq:Z*G p (e+d+1)=W*p^d*G p (e+1)):
    (¬r∣W)↔v r (G p (e+d+1))=v r (G p (e+1)):=by
  have hZero:v r Z=0:=Nat.factorization_eq_zero_of_not_dvd hNo
  have hh:=valuation_balance (r:=r) hp hZ hW hEq
  rw [hZero,if_neg hne,zero_add,add_zero] at hh
  constructor
  · intro h
    have hV:v r W=0:=Nat.factorization_eq_zero_of_not_dvd h
    rw [hV,zero_add] at hh
    exact hh
  · intro hEq'
    have hV:v r W=0:=by omega
    intro h
    have hpV:=hr.factorization_pos_of_dvd hW.ne' h
    change 0<v r W at hpV
    omega

/-- Euler's theorem gives a uniform geometric-return period for
any modulus coprime to the base, not just for a prime modulus. -/
theorem modulus_period {p K:ℕ} (hK:0<K) (hC:p.Coprime K):
    ∃M:ℕ,0<M∧K∣G p M:=by
  by_cases h:K=1
  · subst K;exact ⟨1,by decide,one_dvd _⟩
  let t:=K.totient
  have ht:0<t:=Nat.totient_pos.mpr hK
  have hMod:=Nat.ModEq.pow_totient hC
  change p^t%K=1%K at hMod
  rw [Nat.mod_eq_of_lt (by omega:1<K)] at hMod
  have hG:G (p^t) K%K=0:=by rw [G_mod_one (by omega:1<K) hMod,Nat.mod_self]
  refine ⟨t*K,Nat.mul_pos ht hK,?_⟩
  rw [G_times]
  exact dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr hG) _

/-- Adding a multiple of the next prime power cannot change an
existing finite valuation. -/
theorem valuation_add_high {r A B:ℕ} (hr:r.Prime) (hA:0<A)
    (hB:r^(v r A+1)∣B):
    v r (A+B)=v r A:=by
  obtain ⟨u,hu,hC,hEq⟩:=RevisitDecision.factor_split hA hr
  obtain ⟨k,hk⟩:=hB
  let e:=v r A
  have hForm:A+B=r^e*(u+r*k):=by
    change A=r^e*u at hEq
    change B=r^(e+1)*k at hk
    rw [hEq,hk,pow_succ];ring
  have hNo:¬r∣u+r*k:=by
    intro h
    have hd:=Nat.dvd_sub h (dvd_mul_right r k)
    have he:u+r*k-r*k=u:=by omega
    rw [he] at hd
    exact ((hr.coprime_iff_not_dvd).mp hC) hd
  have hV:v r (u+r*k)=0:=Nat.factorization_eq_zero_of_not_dvd hNo
  rw [hForm,v_mul (pow_pos hr.pos _) (by omega),v_qpow hr,hV]
  simp [e]

/-- A finite set of protected external primes has a common positive
period of exponent increases preserving *all* existing valuations
of this geometric row. No assumption on the size of the old exponent. -/
theorem protected_period {p L:ℕ} (hp:p.Prime) (hL:0<L) (S:Finset ℕ)
    (hS:∀r∈S,r.Prime∧r≠p):
    ∃T:ℕ,0<T∧∀d:ℕ,T∣d→∀r∈S,v r (G p (L+d))=v r (G p L):=by
  classical
  let K:=∏r∈S,r^(v r (G p L)+1)
  have hK:0<K:=Finset.prod_pos fun r hr=>pow_pos (hS r hr).1.pos _
  have hCop:p.Coprime K:=Nat.Coprime.prod_right fun r hr=>
    ((Nat.coprime_primes hp (hS r hr).1).mpr (Ne.symm (hS r hr).2)).pow_right _
  obtain ⟨T,hT,hDiv⟩:=modulus_period hK hCop
  refine ⟨T,hT,?_⟩
  intro d hd r hr
  have hG:G p T∣G p d:=by
    obtain ⟨k,hk⟩:=hd
    rw [hk,G_times]
    exact dvd_mul_right _ _
  have hK':K∣G p d:=hDiv.trans hG
  have hP:r^(v r (G p L)+1)∣K:=Finset.dvd_prod_of_mem (fun r=>r^(v r (G p L)+1)) hr
  have hAdd (j:ℕ):G p (L+j)=G p L+p^L*G p j:=by
    induction j with
    | zero=>simp [G]
    | succ j ih=>rw [show L+(j+1)=L+j+1 by omega,Gsucc,Gsucc,ih,pow_add];ring
  rw [hAdd]
  exact valuation_add_high (hS r hr).1 (Gpos _ _ hL) (dvd_mul_of_dvd_right (hP.trans hK') _)

/-- A lock-compatible, protected move period exists for every state.
When enough p-stock is available, a legal move can preserve every
protected external prime's residual exactly. This is conditional
on affordability; it isolates the remaining resource bottleneck. -/
theorem safe_move_period {p L Z g:ℕ} (hp:p.Prime) (hL:0<L)
    (hg:0<g) (hgL:g∣L) (hGate:∀k:ℕ,G p L∣Z*G p k↔g∣k)
    (S:Finset ℕ) (hS:∀r∈S,r.Prime∧r≠p):
    ∃T:ℕ,0<T∧g∣T∧∀d:ℕ,T∣d→p^d∣Z→
      p^d*G p L∣Z*G p (L+d)∧∀r∈S,v r (G p (L+d))=v r (G p L):=by
  obtain ⟨M,hM,hSafe⟩:=protected_period hp hL S hS
  refine ⟨g*M,Nat.mul_pos hg hM,dvd_mul_right _ _,?_⟩
  intro d hd hPay
  have hgD:g∣d:=(dvd_mul_right _ _).trans hd
  have hMD:M∣d:=(dvd_mul_left _ _).trans hd
  exact ⟨(RevisitLockedGate.move_iff hp hL hgL hGate).mpr ⟨hPay,hgD⟩,hSafe d hMD⟩

#print axioms clear_row_iff
#print axioms protected_period
#print axioms safe_move_period
end RevisitNeutralPeriod
