import Phase19

namespace CrossCarry
open Phase19

/-- Exact two-target certificate with active cross-carries and split funding. -/
theorem split_funded_certificate
    {p q a b c j t v H Dp Dq U J K : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (hpH : p.Coprime H) (hqH : q.Coprime H) (hH : 0<H)
    (hU : U.Coprime (p*q)) (hJ : J.Coprime (p*q)) (hK : K.Coprime (p*q))
    (hP : G p (a+v+j+1)=Dp*q^c*K)
    (hQ : G q (b+c+t+1)=Dq*p^v*J)
    (hS : sig H * (Dp*Dq) = p^j * q^t * U * H) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  let A := a+v+j
  let B := b+c+t
  let m := p^A * q^B * H
  let N := K*J*U
  let R := p^a*q^b
  have hp0 : 0<p := hp.pos
  have hq0 : 0<q := hq.pos
  have hm : 0<m := by unfold m; positivity
  have hR : 0<R := by unfold R; positivity
  have c1 : (p^A).Coprime (q^B) := (hpq.pow_left A).pow_right _
  have c2 : (p^A*q^B).Coprime H := (hpH.pow_left A).mul_left (hqH.pow_left _)
  have hs : sig m = G p (A+1) * G q (B+1) * sig H := by
    unfold m
    rw [sigmul c2,sigmul c1,gpow hp,gpow hq]
  have hc : sig m * R = N*m := by
    rw [hs]
    change G p (a+v+j+1)*G q (b+c+t+1)*sig H*R=N*m
    rw [hP,hQ]
    unfold R N m A B
    calc
      _ = (sig H*(Dp*Dq))*(q^c*K*p^v*J*(p^a*q^b)) := by ring
      _ = _ := by rw [hS]; simp only [pow_add]; ring
  have hr : ((sig m:ℚ)/(m:ℚ))=(N:ℚ)/(R:ℚ) := by
    apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hR))).mpr
    exact_mod_cast hc
  have hN' : N.Coprime (p*q) := (hK.mul_left hJ).mul_left hU
  have hpN : p.Coprime N := (Nat.coprime_mul_iff_right.mp hN').1.symm
  have hqN : q.Coprime N := (Nat.coprime_mul_iff_right.mp hN').2.symm
  have hN : R.Coprime N := (hpN.pow_left a).mul_left (hqN.pow_left b)
  exact ⟨m,hm,by rw [hr,den_of_coprime hR hN]⟩

theorem g_quotient_coprime {p q A c K : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hA : 0<A) (hG : G p A=q^c*K) (hnq : ¬q∣K) :
    K.Coprime (p*q) := by
  have hnp : ¬p∣K := by
    intro h
    exact own_not_dvd hp.one_lt hA (hG ▸ dvd_mul_of_dvd_right h _)
  exact (hp.coprime_iff_not_dvd.mpr hnp).symm.mul_right
    (hq.coprime_iff_not_dvd.mpr hnq).symm

/-- Preserve the length of the second row while replacing its incoming
carry with one paid helper, if the change in the first row makes it quiet. -/
theorem reassign_carry
    {p q a b c v H D U J K : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (hpH : p.Coprime H) (hqH : q.Coprime H) (hH : 0<H)
    (hU : U.Coprime (p*q)) (hJ : J.Coprime (p*q)) (hK : K.Coprime (p*q))
    (hP : G p (a+1)=q^c*K)
    (hQ : G q (b+c+1)=D*p^v*J)
    (hS : sig H * D = q^c * U * H) (hDp : p.Coprime D) (hDq : q.Coprime D)
    (hc : 0<c) (hgood : v=0 ∨ ¬q∣G p v) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  rcases hgood with hv|hv
  · subst v
    have hD : D.Coprime (p*q) := hDp.symm.mul_right hDq.symm
    have hQ' : G q (b+c+0+1)=1*p^0*(D*J) := by simpa using hQ
    have hP' : G p (a+0+0+1)=1*q^c*K := by simpa using hP
    exact split_funded_certificate (v:=0) (j:=0) (c:=c) (t:=0)
      (H:=1) (U:=1) hp hq hpq (by simp) (by simp) (by decide)
      (by simp) (hD.mul_left hJ) hK hP' hQ' (by simp [sig])
  · have hPbad : q∣G p (a+1) := by
      rw [hP]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.ne_of_gt hc)) _
    have hquiet : ¬q∣G p (a+v+1) := by
      intro h
      have hs : a+v+1=(a+1)+v := by omega
      rw [hs,Gadd] at h
      have hh := Nat.dvd_sub h hPbad
      rw [Nat.add_sub_cancel_left] at hh
      rcases hq.dvd_mul.mp hh with hh|hh
      · exact (hq.coprime_iff_not_dvd.mp hpq.symm) (hq.dvd_of_dvd_pow hh)
      · exact hv hh
    exact general_certificate (j:=0) (t:=c) hp hq hpq hpH hqH hH
      (Nat.pos_of_ne_zero (by intro h; simp [h] at hQ; exact
        (Nat.ne_of_gt (Gpos q (b+c+1) (by omega))) hQ))
      hU hJ hQ (by simpa using hS) (by simpa using hquiet)

theorem G_two (n : ℕ) : G 2 n + 1 = 2^n := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    rw [Gsucc,pow_succ]
    omega

theorem mersenne_funded {q e L : ℕ} (hm : q+1=2^(e+1)) (hL : 2∣L) :
    (2:ℕ)^e∣G q L := by
  have hq2 : G q 2=q+1 := by simp [G,Finset.sum_range_succ,Nat.add_comm]
  have hf : (2:ℕ)^e∣G q 2 := by
    rw [hq2,hm,pow_succ]
    exact dvd_mul_right _ _
  obtain ⟨k,hk⟩ := hL
  rw [hk]
  exact period_funding hf

theorem mersenne_sigma {q e : ℕ} (hm : q+1=2^(e+1)) : sig (2^e)=q := by
  rw [gpow Nat.prime_two]
  have h := G_two (e+1)
  omega

/-- At a Mersenne q, a simultaneous shift of the exact p-row carry c=1
 can be paid by a fixed power of 2, avoiding a second round of carry. -/
theorem mersenne_reassign_one {p q a b e K : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (hp2 : p.Coprime 2) (hq2 : q.Coprime 2)
    (hm : q+1=2^(e+1)) (hLen : 2∣b+2)
    (hP : G p (a+1)=q*K) (hKn : ¬q∣K)
    (hGood : (G q (b+2)).factorization p=0 ∨
        ¬q∣G p ((G q (b+2)).factorization p)) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  let F := G q (b+2)
  let D := (2:ℕ)^e
  let v := F.factorization p
  have hF : 0<F := Gpos _ _ (by omega)
  have hDp : p.Coprime D := hp2.pow_right e
  have hDq : q.Coprime D := hq2.pow_right e
  have hFd : D∣F := mersenne_funded hm hLen
  obtain ⟨z,hz⟩ := hFd
  have hz0 : z≠0 := by intro h; simp [h] at hz; omega
  have hD0 : D≠0 := by dsimp [D]; positivity
  have hDv : D.factorization p=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact hp.coprime_iff_not_dvd.mp hDp
  have hzv : z.factorization p=v := by
    unfold v
    rw [hz,Nat.factorization_mul hD0 hz0,Finsupp.add_apply,hDv,zero_add]
  let J := z/p^v
  have hJz : p^v*J=z := by
    dsimp [J]
    rw [←hzv]
    exact Nat.ordProj_mul_ordCompl_eq_self z p
  have hJp : ¬p∣J := by
    intro hd
    obtain ⟨w,hw⟩ := hd
    have h := hp.pow_dvd_iff_le_factorization (k:=v+1) hz0
    have hd' : p^(v+1)∣z := ⟨w,by rw [←hJz,hw,pow_succ,mul_assoc]⟩
    have hcontra := h.mp hd'
    omega
  have hF' : F=D*p^v*J := by rw [hz,mul_assoc,hJz]
  have hJq : ¬q∣J := by
    intro hd
    have hD := dvd_mul_of_dvd_right hd (D*p^v)
    have hy : q∣F := hF' ▸ hD
    exact own_not_dvd hq.one_lt (show 0<b+2 by omega) hy
  have hJ : J.Coprime (p*q) :=
    ((hp.coprime_iff_not_dvd.mpr hJp).symm).mul_right (hq.coprime_iff_not_dvd.mpr hJq).symm
  have hPk : G p (a+1)=q^1*K := by simpa using hP
  have hK := g_quotient_coprime hp hq (show 0<a+1 by omega) hPk hKn
  exact reassign_carry (c:=1) (v:=v) (U:=1) hp hq hpq hDp hDq
    (by dsimp [D]; positivity) (by simp) hJ hK hPk
    (by simpa [F] using hF') (by rw [mersenne_sigma hm]; simp)
    hDp hDq (by decide) hGood

#print axioms split_funded_certificate
#print axioms reassign_carry
#print axioms mersenne_reassign_one

/-- Exact valuation extraction with the exponent named by factorization. -/
theorem exact_factor {q F : ℕ} (hq : q.Prime) (hF : F≠0) :
    ∃ K : ℕ, F=q^(F.factorization q)*K ∧ ¬q∣K := by
  let v := F.factorization q
  let K := F/q^v
  have hk : q^v*K=F := Nat.ordProj_mul_ordCompl_eq_self _ _
  refine ⟨K,hk.symm,?_⟩
  intro h
  obtain ⟨y,hy⟩ := h
  have hd : q^(v+1)∣F := ⟨y,by rw [←hk,hy,pow_succ,mul_assoc]⟩
  have h' := (hq.pow_dvd_iff_le_factorization hF).mp hd
  change F.factorization q+1≤F.factorization q at h'
  omega

theorem extract_funded_at_value {p q L D : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hL : 0<L) (hD : p.Coprime D) (h : D∣G q L) :
    ∃ J : ℕ, G q L=D*p^((G q L).factorization p)*J ∧ J.Coprime (p*q) := by
  obtain ⟨v,J,hF,hJ⟩ := extract_funded hp hq hL h
  have h0 : G q L≠0 := Nat.ne_of_gt (Gpos _ _ hL)
  have hJ0 : J≠0 := by intro h; simp [h] at hF; exact h0 hF
  have hD0 : D≠0 := by intro h; simp [h] at hF; exact h0 hF
  have hp0 : p≠0 := Nat.ne_of_gt hp.pos
  have hDp : D.factorization p=0 :=
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hD)
  have hJp : J.factorization p=0 :=
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp
      (Nat.coprime_mul_iff_right.mp hJ).1.symm)
  have hv : (G q L).factorization p=v := by
    rw [hF,Nat.factorization_mul (Nat.mul_ne_zero hD0 (pow_ne_zero _ hp0)) hJ0,
      Nat.factorization_mul hD0 (pow_ne_zero _ hp0),Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,hDp,hJp,hp.factorization_self]
    simp
  exact ⟨J,by rw [hv]; exact hF,hJ⟩

/-- A menu of exact q charges at one funded q-row length turns the
remaining question into one bound on the intrinsic first-row charge. -/
theorem charge_buffer_certificate {p q a b k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (hMenu : ∀ t≤k, ∃ H D U : ℕ, 0<H ∧ p.Coprime H ∧ q.Coprime H ∧
      p.Coprime D ∧ D∣G q (b+k+1) ∧ U.Coprime (p*q) ∧ sig H*D=q^t*U*H)
    (hBound : (G p (a+(G q (b+k+1)).factorization p+1)).factorization q≤k) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  let v := (G q (b+k+1)).factorization p
  let c := (G p (a+v+1)).factorization q
  let t := k-c
  have hct : c+t=k := by dsimp [t]; change c≤k at hBound; omega
  have ht : t≤k := by omega
  obtain ⟨H,D,U,hH,hpH,hqH,hpD,hFD,hU,hS⟩ := hMenu t ht
  obtain ⟨J,hF,hJ⟩ := extract_funded_at_value hp hq (show 0<b+k+1 by omega) hpD hFD
  obtain ⟨K,hP,hKq⟩ := exact_factor hq (Nat.ne_of_gt (Gpos p (a+v+1) (by omega)))
  have hPK : G p (a+v+1)=q^c*K := hP
  have hK := g_quotient_coprime hp hq (show 0<a+v+1 by omega) hPK hKq
  have hb : b+c+t+1=b+k+1 := by omega
  exact split_funded_certificate (c:=c) (t:=t) (v:=v) (j:=0) (Dp:=1) hp hq hpq
    hpH hqH hH hU hJ hK (by simpa using hP) (by rw [hb]; exact hF)
    (by simpa using hS)

/-- Mersenne q: use either the intrinsic carry or a fixed power of 2,
with no assumption on the unshifted first row. -/
theorem mersenne_binary_buffer {p q a b e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (hp2 : p.Coprime 2) (hq2 : q.Coprime 2)
    (hm : q+1=2^(e+1)) (hLen : 2∣b+2)
    (hBound : ¬q^2 ∣ G p (a+(G q (b+2)).factorization p+1)) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b := by
  apply charge_buffer_certificate (k:=1) hp hq hpq
  · intro t ht
    have ht' : t=0 ∨ t=1 := by omega
    rcases ht' with rfl|rfl
    · exact ⟨1,1,1,by decide,by simp,by simp,by simp,one_dvd _,by simp,by simp [sig]⟩
    · refine ⟨2^e,2^e,1,by positivity,hp2.pow_right _,hq2.pow_right _,hp2.pow_right _,
          mersenne_funded hm hLen,by simp,?_⟩
      rw [mersenne_sigma hm]
      simp
  · have hne : G p (a+(G q (b+2)).factorization p+1)≠0 :=
      Nat.ne_of_gt (Gpos _ _ (by omega))
    have hn := (not_congr (hq.pow_dvd_iff_le_factorization (k:=2) hne)).mp hBound
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge hn)

#print axioms exact_factor
#print axioms charge_buffer_certificate
#print axioms mersenne_binary_buffer
end CrossCarry
