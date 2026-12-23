import GatedCarry

namespace TripleCarry
open Phase19 CrossCarry ChargeArithmetic GatedCarry

def Quiet (x L p q r : ℕ) : Prop := (G x L).Coprime (p*q*r)

theorem coprime_three {p q r N : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hP : ¬p∣N) (hQ : ¬q∣N) (hR : ¬r∣N) : N.Coprime (p*q*r) :=
  (((hp.coprime_iff_not_dvd.mpr hP).symm).mul_right
    (hq.coprime_iff_not_dvd.mpr hQ).symm).mul_right (hr.coprime_iff_not_dvd.mpr hR).symm

theorem coprime_three_parts {p q r N : ℕ} (h : N.Coprime (p*q*r)) :
    p.Coprime N ∧ q.Coprime N ∧ r.Coprime N := by
  have h₁ := Nat.coprime_mul_iff_right.mp h
  have h₂ := Nat.coprime_mul_iff_right.mp h₁.1
  exact ⟨h₂.1.symm,h₂.2.symm,h₁.2.symm⟩

structure Payment (p q r A tq tr : ℕ) where
  H : ℕ
  D : ℕ
  U : ℕ
  hH : 0<H
  hHc : H.Coprime (p*q*r)
  hDc : D.Coprime (p*q*r)
  hU : U.Coprime (p*q*r)
  hD : D∣G p A
  hRatio : sig H*D=q^tq*r^tr*U*H

def Payment.extend {p q r d n tq tr : ℕ}
    (P : Payment p q r d tq tr) (h : d∣n) : Payment p q r n tq tr :=
  { P with hD := by obtain ⟨k,rfl⟩ := h; exact period_funding P.hD }

theorem factorization_mul_coprime_left {p D X : ℕ} (hp : p.Prime)
    (hD : p.Coprime D) (hD0 : D≠0) (hX0 : X≠0) :
    (D*X).factorization p=X.factorization p := by
  rw [Nat.factorization_mul hD0 hX0,Finsupp.add_apply,
    factorization_coprime_zero hp hD,zero_add]

/-- One unchanged source row funds a two-coordinate helper; the other
two rows need not supply anything once their lengths have been chosen. -/
theorem anchor_certificate {p q r a b c tq tr : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (H : Payment p q r (a+1) tq tr)
    (hQ : Quiet q (b+(G p (a+1)).factorization q+tq+1) p q r)
    (hR : Quiet r (c+(G p (a+1)).factorization r+tr+1) p q r) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b*r^c := by
  let F := G p (a+1)
  let v := F.factorization q
  let w := F.factorization r
  let B := b+v+tq
  let C := c+w+tr
  let m := p^a*q^B*r^C*H.H
  let T := p^a*q^b*r^c
  obtain ⟨X,hFX⟩ := H.hD
  have hF0 : F≠0 := Nat.ne_of_gt (Gpos _ _ (by omega))
  have hFD : F=H.D*X := hFX
  have hD0 : H.D≠0 := by intro h; simp [h] at hFD; exact hF0 hFD
  have hX0 : X≠0 := by intro h; simp [h] at hFD; exact hF0 hFD
  obtain ⟨_,hqD,hrD⟩ := coprime_three_parts H.hDc
  obtain ⟨K,hK,hKqr⟩ := two_prime_split hq hr hqr hX0
  have hv : v=X.factorization q := by
    unfold v; rw [hFD]
    exact factorization_mul_coprime_left hq hqD hD0 hX0
  have hw : w=X.factorization r := by
    unfold w; rw [hFD]
    exact factorization_mul_coprime_left hr hrD hD0 hX0
  have hF : F=H.D*q^v*r^w*K := by
    calc
      F = H.D*X := hFD
      _ = H.D*(q^(X.factorization q)*r^(X.factorization r)*K) := congrArg (fun x : ℕ => H.D*x) hK
      _ = _ := by rw [hv,hw]; ring
  have hKp : ¬p∣K := by
    intro h
    have hd : p∣F := by rw [hF]; exact dvd_mul_of_dvd_right h _
    exact own_not_dvd hp.one_lt (show 0<a+1 by omega) hd
  have hKp' := (hp.coprime_iff_not_dvd.mpr hKp).symm
  have hKc : K.Coprime (p*q*r) :=
    (hKp'.mul_right (Nat.coprime_mul_iff_right.mp hKqr).1).mul_right
      (Nat.coprime_mul_iff_right.mp hKqr).2
  obtain ⟨hpH,hqH,hrH⟩ := coprime_three_parts H.hHc
  have hp0 : 0<p := hp.pos
  have hq0 : 0<q := hq.pos
  have hr0 : 0<r := hr.pos
  have hH0 : 0<H.H := H.hH
  have hm : 0<m := by unfold m; positivity
  have hT : 0<T := by unfold T; positivity
  have h1 : (p^a).Coprime (q^B) := (hpq.pow_left _).pow_right _
  have h2 : (p^a*q^B).Coprime (r^C) :=
    ((hpr.pow_left _).pow_right _).mul_left ((hqr.pow_left _).pow_right _)
  have h3 : (p^a*q^B*r^C).Coprime H.H :=
    ((hpH.pow_left _).mul_left (hqH.pow_left _)).mul_left (hrH.pow_left _)
  have hSigma : sig m=F*G q (B+1)*G r (C+1)*sig H.H := by
    unfold m F
    rw [sigmul h3,sigmul h2,sigmul h1,gpow hp,gpow hq,gpow hr]
  let Z := K*G q (B+1)*G r (C+1)*H.U
  have hNum : sig m*T = Z*m := by
    rw [hSigma,hF]
    unfold T Z m B C
    calc
      _ = (sig H.H*H.D)*(q^v*r^w*K*G q (b+v+tq+1)*G r (c+w+tr+1)*(p^a*q^b*r^c)) := by ring
      _ = _ := by rw [H.hRatio]; simp only [pow_add]; ring
  have hQ' : (G q (B+1)).Coprime (p*q*r) := hQ
  have hR' : (G r (C+1)).Coprime (p*q*r) := hR
  have hZ : Z.Coprime (p*q*r) :=
    ((hKc.mul_left hQ').mul_left hR').mul_left H.hU
  obtain ⟨hpZ,hqZ,hrZ⟩ := coprime_three_parts hZ
  have hTZ : T.Coprime Z := ((hpZ.pow_left _).mul_left (hqZ.pow_left _)).mul_left (hrZ.pow_left _)
  have hRat : ((sig m:ℚ)/(m:ℚ))=(Z:ℚ)/(T:ℚ) := by
    apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT))).mpr
    exact_mod_cast hNum
  exact ⟨m,hm,by rw [hRat,den_of_coprime hT hTZ]⟩

def bit (d L : ℕ) : ℕ := if d∣L then 1 else 0
theorem bit_le (d L : ℕ) : bit d L≤1 := by unfold bit; split <;> decide
theorem bit_quiet {d L : ℕ} (hd : 1<d) : ¬d∣L+bit d L := by
  by_cases h : d∣L
  · intro h'
    have hh : d∣L+1 := by simpa [bit,h] using h'
    have h1 := Nat.dvd_sub hh h
    rw [Nat.add_sub_cancel_left] at h1
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hd) h1
  · simp [bit,h]

theorem anchor_two_bits {p q r a b c dq dr : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (hdq : 1<dq) (hdr : 1<dr)
    (hqGate : ∀ L, ¬dq∣L → Quiet q L p q r)
    (hrGate : ∀ L, ¬dr∣L → Quiet r L p q r)
    (bank : ∀ e f : ℕ, e≤1 → f≤1 → Payment p q r (a+1) e f) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b*r^c := by
  let B := b+(G p (a+1)).factorization q+1
  let C := c+(G p (a+1)).factorization r+1
  let e := bit dq B
  let f := bit dr C
  have hB : b+(G p (a+1)).factorization q+e+1=B+e := by unfold B; omega
  have hC : c+(G p (a+1)).factorization r+f+1=C+f := by unfold C; omega
  exact anchor_certificate hp hq hr hpq hpr hqr
    (bank e f (bit_le _ _) (bit_le _ _))
    (by rw [hB]; exact hqGate _ (bit_quiet hdq))
    (by rw [hC]; exact hrGate _ (bit_quiet hdr))

theorem anchor_one_bit {p q r a b c dq : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (hdq : 1<dq) (hqGate : ∀ L, ¬dq∣L → Quiet q L p q r)
    (hR0 : ¬r∣G p (a+1)) (hR : Quiet r (c+1) p q r)
    (bank : ∀ e : ℕ, e≤1 → Payment p q r (a+1) e 0) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b*r^c := by
  let B := b+(G p (a+1)).factorization q+1
  let e := bit dq B
  have hB : b+(G p (a+1)).factorization q+e+1=B+e := by unfold B; omega
  have hv : (G p (a+1)).factorization r=0 := Nat.factorization_eq_zero_of_not_dvd hR0
  exact anchor_certificate hp hq hr hpq hpr hqr (bank e (bit_le _ _))
    (by rw [hB]; exact hqGate _ (bit_quiet hdq))
    (by simpa [hv] using hR)

theorem all_quiet {p q r a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (hPq : ¬q∣G p (a+1)) (hPr : ¬r∣G p (a+1))
    (hQ : Quiet q (b+1) p q r) (hR : Quiet r (c+1) p q r) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=p^a*q^b*r^c := by
  let H : Payment p q r (a+1) 0 0 :=
    ⟨1,1,1,by decide,by simp,by simp,by simp,one_dvd _,by simp [sig]⟩
  have hv := Nat.factorization_eq_zero_of_not_dvd hPq
  have hw := Nat.factorization_eq_zero_of_not_dvd hPr
  exact anchor_certificate hp hq hr hpq hpr hqr H
    (by simpa [hv] using hQ) (by simpa [hw] using hR)

#print axioms anchor_certificate
#print axioms anchor_two_bits
end TripleCarry
