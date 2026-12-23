import ChargeArithmetic

namespace GatedCarry
open Phase19 CrossCarry ChargeArithmetic

/-- Finite checking is used only to establish the exact return period,
not to test the conjecture on finitely many exponents. -/
theorem exact_gate_from_remainders {x y d n : ℕ} (hd : 0<d)
    (hReturn : y∣G x d)
    (hRemainders : ∀ i : Fin d, 0 < i.val → ¬y∣G x i.val) :
    y∣G x n ↔ d∣n := by
  constructor
  · intro h
    let j := n%d
    let k := n/d
    have hj : j<d := Nat.mod_lt _ hd
    have hnk : j+d*k=n := Nat.mod_add_div n d
    have hs : y∣G x (d*k) := period_funding hReturn
    have hh : y∣G x j := by
      rw [←hnk,Gadd] at h
      simpa using (Nat.dvd_sub h (dvd_mul_of_dvd_right hs (x^j)))
    by_contra! hdv
    have hj0 : 0<j := by
      by_contra! hz
      exact hdv (Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero hz))
    exact hRemainders ⟨j,hj⟩ hj0 hh
  · rintro ⟨k,rfl⟩
    exact period_funding hReturn

theorem next_quiet_gap {p q A t : ℕ} (hp : p.Prime) (hqp : q.Coprime p)
    (hA : p∣G q A) (ht : ¬p∣G q t) : ¬p∣G q (A+t) := by
  intro h
  rw [Gadd] at h
  have h' := Nat.dvd_sub h hA
  rw [Nat.add_sub_cancel_left] at h'
  rcases hp.dvd_mul.mp h' with hd|hd
  · exact (hp.coprime_iff_not_dvd.mp hqp.symm) (hp.dvd_of_dvd_pow hd)
  · exact ht hd

/-- Keep the source exponent unchanged. A paid helper can add a return
on top of the existing cross-carry and thereby turn off the other row. -/
theorem source_gated_carry {p q a b d H D t U : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (_hActive : q∣G p (a+1)) (hGate : d∣a+1)
    (hH0 : 0<H) (hpH : p.Coprime H) (hqH : q.Coprime H) (hqD : q.Coprime D)
    (hD : D∣G p d) (hU : U.Coprime (p*q))
    (hIdentity : sig H*D=q^t*U*H) (hGap : ¬p∣G q t) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  let c := (G p (a+1)).factorization q
  obtain ⟨K,hP,hKq⟩ := exact_factor hq (Nat.ne_of_gt (Gpos p (a+1) (by omega)))
  have hPK : G p (a+1)=q^c*K := hP
  have hK := g_quotient_coprime hp hq (show 0<a+1 by omega) hPK hKq
  by_cases hL : p∣G q (b+c+1)
  · have hD' : D∣G p (a+1) := by
      obtain ⟨n,hn⟩ := hGate
      rw [hn]
      exact period_funding hD
    obtain ⟨J,hJ,hJc⟩ := extract_funded_at_value hq hp (show 0<a+1 by omega) hqD hD'
    have hJc' : J.Coprime (p*q) := by rwa [mul_comm p q]
    have hLt : ¬p∣G q (b+c+t+1) := by
      have hAdd : (b+c+1)+t=b+c+t+1 := by omega
      rw [←hAdd]
      exact next_quiet_gap hp hpq.symm hL hGap
    have hI := own_not_dvd hq.one_lt (show 0<b+c+t+1 by omega)
    have hQ := (hp.coprime_iff_not_dvd.mpr hLt).symm.mul_right
      (hq.coprime_iff_not_dvd.mpr hI).symm
    exact split_funded_certificate (c:=c) (t:=t) (v:=0) (j:=0) (Dp:=D) (Dq:=1)
      (J:=G q (b+c+t+1)) (K:=J)
      hp hq hpq hpH hqH hH0 hU hQ hJc' (by simpa using hJ) (by simp)
      (by simpa using hIdentity)
  · have hQn := own_not_dvd hq.one_lt (show 0<b+c+1 by omega)
    have hQ := (hp.coprime_iff_not_dvd.mpr hL).symm.mul_right
      (hq.coprime_iff_not_dvd.mpr hQn).symm
    exact split_funded_certificate (c:=c) (t:=0) (v:=0) (j:=0)
      (H:=1) (Dp:=1) (Dq:=1) (U:=1) (J:=G q (b+c+1)) (K:=K)
      hp hq hpq (by simp) (by simp) (by decide) (by simp) hQ hK
      (by simpa using hPK) (by simp) (by simp [sig])

structure GateCertificate (p q : ℕ) where
  d : ℕ
  H : ℕ
  D : ℕ
  t : ℕ
  U : ℕ
  gate : ∀ A : ℕ, q∣G p A → d∣A
  posH : 0<H
  copH₁ : p.Coprime H
  copH₂ : q.Coprime H
  copD : q.Coprime D
  funding : D∣G p d
  copU : U.Coprime (p*q)
  ratio : sig H*D=q^t*U*H
  gap : ¬p∣G q t

/-- Two source certificates imply the complete fixed-pair conjecture,
without any restriction on either exponent. -/
theorem close_pair_from_gates {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p.Coprime q) (P : GateCertificate p q) (Q : GateCertificate q p)
    (a b : ℕ) : ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  by_cases hP : q∣G p (a+1)
  · exact source_gated_carry hp hq hpq hP (P.gate _ hP)
      P.posH P.copH₁ P.copH₂ P.copD P.funding P.copU P.ratio P.gap
  by_cases hQ : p∣G q (b+1)
  · obtain ⟨m,hm,he⟩ := source_gated_carry hq hp hpq.symm hQ (Q.gate _ hQ)
      Q.posH Q.copH₁ Q.copH₂ Q.copD Q.funding Q.copU Q.ratio Q.gap
    exact ⟨m,hm,by rw [he,mul_comm]⟩
  have hPn := own_not_dvd hp.one_lt (show 0<a+1 by omega)
  have hQn := own_not_dvd hq.one_lt (show 0<b+1 by omega)
  have hPc := (hp.coprime_iff_not_dvd.mpr hPn).symm.mul_right
    (hq.coprime_iff_not_dvd.mpr hP).symm
  have hQc := (hp.coprime_iff_not_dvd.mpr hQ).symm.mul_right
    (hq.coprime_iff_not_dvd.mpr hQn).symm
  exact split_funded_certificate (c:=0) (j:=0) (t:=0) (v:=0)
    (H:=1) (Dp:=1) (Dq:=1) (U:=1) (J:=G q (b+1)) (K:=G p (a+1))
    hp hq hpq (by simp) (by simp) (by decide) (by simp) hQc hPc
    (by simp) (by simp) (by simp [sig])

private theorem sig4 : sig 4=7 := by
  change sig (2^2)=7
  rw [gpow Nat.prime_two]
  decide

private theorem sig38 : sig 38=60 := by
  change sig (2*19)=60
  rw [sigmul (by decide : (2:ℕ).Coprime 19),sigprime Nat.prime_two,sigprime (by decide : Nat.Prime 19)]

def gate3to7 : GateCertificate 3 7 where
  d := 6
  H := 4
  D := 4
  t := 1
  U := 1
  gate A := (exact_gate_from_remainders (x:=3) (y:=7) (d:=6) (n:=A)
    (by decide) (by decide) (by decide)).mp
  posH := by decide
  copH₁ := by decide
  copH₂ := by decide
  copD := by decide
  funding := by decide
  copU := by decide
  ratio := by rw [sig4]; decide
  gap := by decide

def gate7to3 : GateCertificate 7 3 where
  d := 3
  H := 38
  D := 19
  t := 1
  U := 10
  gate A := (exact_gate_from_remainders (x:=7) (y:=3) (d:=3) (n:=A)
    (by decide) (by decide) (by decide)).mp
  posH := by decide
  copH₁ := by decide
  copH₂ := by decide
  copD := by decide
  funding := by decide
  copU := by decide
  ratio := by rw [sig38]; decide
  gap := by decide

theorem full_pair_3_7 (a b : ℕ) : ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=3^a*7^b :=
  close_pair_from_gates Nat.prime_three Nat.prime_seven (by decide) gate3to7 gate7to3 a b

#print axioms close_pair_from_gates
#print axioms full_pair_3_7
end GatedCarry
