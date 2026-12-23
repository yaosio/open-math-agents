import TripleCarry

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace Triple3731
open Phase19 GatedCarry TripleCarry

private theorem p3 : Nat.Prime 3 := by decide
private theorem p7 : Nat.Prime 7 := by decide
private theorem p31 : Nat.Prime 31 := by decide
private theorem c37 : (3:ℕ).Coprime 7 := by decide
private theorem c331 : (3:ℕ).Coprime 31 := by decide
private theorem c731 : (7:ℕ).Coprime 31 := by decide

theorem gate37 (n : ℕ) : 7∣G 3 n ↔ 6∣n :=
  exact_gate_from_remainders (by decide) (by decide) (by decide)
theorem gate331 (n : ℕ) : 31∣G 3 n ↔ 30∣n :=
  exact_gate_from_remainders (by decide) (by decide) (by decide)
theorem gate73 (n : ℕ) : 3∣G 7 n ↔ 3∣n :=
  exact_gate_from_remainders (by decide) (by decide) (by decide)
theorem gate731 (n : ℕ) : 31∣G 7 n ↔ 15∣n :=
  exact_gate_from_remainders (by decide) (by decide) (by decide)
theorem gate313 (n : ℕ) : 3∣G 31 n ↔ 3∣n :=
  exact_gate_from_remainders (by decide) (by decide) (by decide)
theorem gate317 (n : ℕ) : 7∣G 31 n ↔ 6∣n :=
  exact_gate_from_remainders (by decide) (by decide) (by decide)

theorem q3 (L : ℕ) (h : ¬6∣L) : Quiet 3 L 3 7 31 :=
  coprime_three p3 p7 p31 (own_not_dvd p3.one_lt (by omega))
    (fun hd => h ((gate37 _).mp hd))
    (fun hd => h ((by decide : 6∣30).trans ((gate331 _).mp hd)))
theorem q7 (L : ℕ) (h : ¬3∣L) : Quiet 7 L 3 7 31 :=
  coprime_three p3 p7 p31 (fun hd => h ((gate73 _).mp hd))
    (own_not_dvd p7.one_lt (by omega))
    (fun hd => h ((by decide : 3∣15).trans ((gate731 _).mp hd)))
theorem q31 (L : ℕ) (h : ¬3∣L) : Quiet 31 L 3 7 31 :=
  coprime_three p3 p7 p31 (fun hd => h ((gate313 _).mp hd))
    (fun hd => h ((by decide : 3∣6).trans ((gate317 _).mp hd)))
    (own_not_dvd p31.one_lt (by omega))

theorem quiet_rotate {x L p q r : ℕ} (h : Quiet x L p q r) : Quiet x L r p q := by
  unfold Quiet at *
  have he : r*p*q=p*q*r := by ring
  rw [he]
  exact h

theorem quiet_rotate' {x L p q r : ℕ} (h : Quiet x L p q r) : Quiet x L q p r := by
  unfold Quiet at *
  rw [mul_comm q p]
  exact h

private theorem sigP2 (e : ℕ) : sig (2^e)=G 2 (e+1) := gpow Nat.prime_two e

private theorem pr61 : Nat.Prime 61 := by decide
private theorem pr19 : Nat.Prime 19 := by decide
private theorem pr83 : Nat.Prime 83 := by decide
private theorem pr331 : Nat.Prime 331 := by decide
private theorem pr159871 : Nat.Prime 159871 := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide,fun m hl hu => ?_⟩
  have hs : Nat.sqrt 159871<400 := Nat.sqrt_lt.mpr (by decide)
  have hg : ∀ i : Fin 400, 2 ≤ i.val → ¬i.val∣159871 := by decide
  exact hg ⟨m,by omega⟩ hl

def nonePay (p q r A : ℕ) : Payment p q r A 0 0 :=
  ⟨1,1,1,by decide,by simp,by simp,by simp,one_dvd _,by simp [sig]⟩

def p3e : Payment 3 7 31 6 1 0 where
  H := 2^2
  D := 4
  U := 1
  hH := by decide
  hHc := by decide
  hDc := by decide
  hU := by decide
  hD := by decide
  hRatio := by rw [sigP2]; decide

def p3f : Payment 3 7 31 30 0 1 where
  H := 61
  D := 61
  U := 2
  hH := by decide
  hHc := by decide
  hDc := by decide
  hU := by decide
  hD := by
    change 61∣G 3 (10*3)
    exact period_funding (by decide : 61∣G 3 10)
  hRatio := by rw [sigprime pr61]; decide

def p3both : Payment 3 7 31 30 1 1 where
  H := 2^2*61
  D := 4*61
  U := 2
  hH := by decide
  hHc := by decide
  hDc := by decide
  hU := by decide
  hD := (by decide : (4:ℕ).Coprime 61).mul_dvd_of_dvd_of_dvd
    (show 4∣G 3 (6*5) from period_funding (by decide : 4∣G 3 6)) p3f.hD
  hRatio := by rw [sigmul (by decide : (2^2:ℕ).Coprime 61),sigP2,sigprime pr61]; decide

def p7e : Payment 7 3 31 3 1 0 where
  H := 2^1*19
  D := 19
  U := 10
  hH := by decide
  hHc := by decide
  hDc := by decide
  hU := by decide
  hD := by decide
  hRatio := by rw [sigmul (by decide : (2^1:ℕ).Coprime 19),sigP2,sigprime pr19]; decide

def p7f : Payment 7 3 31 15 0 1 where
  H := 2^4*159871
  D := 159871
  U := 9992
  hH := by decide
  hHc := by decide
  hDc := by decide
  hU := by decide
  hD := by decide
  hRatio := by
    rw [sigmul (by decide : (2^4:ℕ).Coprime 159871),sigP2,sigprime pr159871]
    decide

def p7both : Payment 7 3 31 15 1 1 where
  H := 2^9*19*159871
  D := 19*159871
  U := 68695
  hH := by decide
  hHc := by decide
  hDc := by decide
  hU := by decide
  hD := (by decide : (19:ℕ).Coprime 159871).mul_dvd_of_dvd_of_dvd
    (show 19∣G 7 (3*5) from period_funding (by decide : 19∣G 7 3)) p7f.hD
  hRatio := by
    rw [sigmul (by decide : (2^9*19:ℕ).Coprime 159871),
      sigmul (by decide : (2^9:ℕ).Coprime 19),sigP2,sigprime pr19,sigprime pr159871]
    decide

def p31e : Payment 31 3 7 3 1 0 where
  H := 2^1*331
  D := 331
  U := 166
  hH := by decide
  hHc := by decide
  hDc := by decide
  hU := by decide
  hD := by decide
  hRatio := by rw [sigmul (by decide : (2^1:ℕ).Coprime 331),sigP2,sigprime pr331]; decide

def p31f : Payment 31 3 7 3 0 1 where
  H := 2^2*331
  D := 331
  U := 83
  hH := by decide
  hHc := by decide
  hDc := by decide
  hU := by decide
  hD := by decide
  hRatio := by rw [sigmul (by decide : (2^2:ℕ).Coprime 331),sigP2,sigprime pr331]; decide

def p31both : Payment 31 3 7 3 1 1 where
  H := 331*83
  D := 331
  U := 16
  hH := by decide
  hHc := by decide
  hDc := by decide
  hU := by decide
  hD := by decide
  hRatio := by rw [sigmul (by decide : (331:ℕ).Coprime 83),sigprime pr331,sigprime pr83]; decide

def bank3 (A : ℕ) (h : 30∣A) (e f : ℕ) (he : e≤1) (hf : f≤1) :
    Payment 3 7 31 A e f := by
  by_cases hE : e=0
  · subst e
    by_cases hF : f=0
    · subst f; exact nonePay _ _ _ _
    · have hF1 : f=1 := by omega
      subst f; exact p3f.extend h
  · have hE1 : e=1 := by omega
    subst e
    by_cases hF : f=0
    · subst f; exact p3e.extend ((by decide : 6∣30).trans h)
    · have hF1 : f=1 := by omega
      subst f; exact p3both.extend h

def bank7 (A : ℕ) (h : 15∣A) (e f : ℕ) (he : e≤1) (hf : f≤1) :
    Payment 7 3 31 A e f := by
  by_cases hE : e=0
  · subst e
    by_cases hF : f=0
    · subst f; exact nonePay _ _ _ _
    · have hF1 : f=1 := by omega
      subst f; exact p7f.extend h
  · have hE1 : e=1 := by omega
    subst e
    by_cases hF : f=0
    · subst f; exact p7e.extend ((by decide : 3∣15).trans h)
    · have hF1 : f=1 := by omega
      subst f; exact p7both.extend h

def bank31 (A : ℕ) (h : 3∣A) (e f : ℕ) (he : e≤1) (hf : f≤1) :
    Payment 31 3 7 A e f := by
  by_cases hE : e=0
  · subst e
    by_cases hF : f=0
    · subst f; exact nonePay _ _ _ _
    · have hF1 : f=1 := by omega
      subst f; exact p31f.extend h
  · have hE1 : e=1 := by omega
    subst e
    by_cases hF : f=0
    · subst f; exact p31e.extend h
    · have hF1 : f=1 := by omega
      subst f; exact p31both.extend h

def bank3one (A : ℕ) (h : 6∣A) (e : ℕ) (he : e≤1) :
    Payment 3 7 31 A e 0 := by
  by_cases hh : e=0
  · subst e; exact nonePay _ _ _ _
  · have he1 : e=1 := by omega
    subst e; exact p3e.extend h

def bank7one (A : ℕ) (h : 3∣A) (e : ℕ) (he : e≤1) :
    Payment 7 3 31 A e 0 := by
  by_cases hh : e=0
  · subst e; exact nonePay _ _ _ _
  · have he1 : e=1 := by omega
    subst e; exact p7e.extend h

/-- Every exponent triple on 3, 7 and 31 is obtained, with
a priority rule selecting whichever source row is already cross-active. -/
theorem full_3_7_31 (a b c : ℕ) :
    ∃ m : ℕ, 0<m ∧ ((sig m : ℚ)/(m:ℚ)).den=3^a*7^b*31^c := by
  by_cases hcA : 3∣G 31 (c+1) ∨ 7∣G 31 (c+1)
  · have hc3 : 3∣c+1 := hcA.elim (fun h => (gate313 _).mp h)
      (fun h => (by decide : 3∣6).trans ((gate317 _).mp h))
    obtain ⟨m,hm,he⟩ := anchor_two_bits (a:=c) (b:=a) (c:=b) (dq:=6) (dr:=3)
      p31 p3 p7 c331.symm c731.symm c37 (by decide) (by decide)
      (fun L h => quiet_rotate (q3 L h)) (fun L h => quiet_rotate (q7 L h))
      (bank31 _ hc3)
    exact ⟨m,hm,by rw [he]; ring⟩
  have hQ31 : Quiet 31 (c+1) 3 7 31 := coprime_three p3 p7 p31
    (fun h => hcA (Or.inl h)) (fun h => hcA (Or.inr h))
    (own_not_dvd p31.one_lt (by omega))
  by_cases hbA : 3∣G 7 (b+1) ∨ 31∣G 7 (b+1)
  · have hb3 : 3∣b+1 := hbA.elim (fun h => (gate73 _).mp h)
      (fun h => (by decide : 3∣15).trans ((gate731 _).mp h))
    by_cases hb15 : 15∣b+1
    · obtain ⟨m,hm,he⟩ := anchor_two_bits (a:=b) (b:=a) (c:=c) (dq:=6) (dr:=3)
        p7 p3 p31 c37.symm c731 c331 (by decide) (by decide)
        (fun L h => quiet_rotate' (q3 L h)) (fun L h => quiet_rotate' (q31 L h))
        (bank7 _ hb15)
      exact ⟨m,hm,by rw [he]; ring⟩
    · obtain ⟨m,hm,he⟩ := anchor_one_bit (a:=b) (b:=a) (c:=c) (dq:=6)
        p7 p3 p31 c37.symm c731 c331 (by decide)
        (fun L h => quiet_rotate' (q3 L h))
        (fun h => hb15 ((gate731 _).mp h)) (quiet_rotate' hQ31)
        (bank7one _ hb3)
      exact ⟨m,hm,by rw [he]; ring⟩
  have hQ7 : Quiet 7 (b+1) 3 7 31 := coprime_three p3 p7 p31
    (fun h => hbA (Or.inl h)) (own_not_dvd p7.one_lt (by omega)) (fun h => hbA (Or.inr h))
  by_cases haA : 7∣G 3 (a+1) ∨ 31∣G 3 (a+1)
  · have ha6 : 6∣a+1 := haA.elim (fun h => (gate37 _).mp h)
      (fun h => (by decide : 6∣30).trans ((gate331 _).mp h))
    by_cases ha30 : 30∣a+1
    · exact anchor_two_bits (dq:=3) (dr:=3) p3 p7 p31 c37 c331 c731 (by decide) (by decide)
        q7 q31 (bank3 _ ha30)
    · exact anchor_one_bit (dq:=3) p3 p7 p31 c37 c331 c731 (by decide) q7
        (fun h => ha30 ((gate331 _).mp h)) hQ31 (bank3one _ ha6)
  · exact all_quiet p3 p7 p31 c37 c331 c731
      (fun h => haA (Or.inl h)) (fun h => haA (Or.inr h)) hQ7 hQ31

theorem full_3_7_31_divisors (a b c : ℕ) :
    ∃ m : ℕ, 0<m ∧ (((∑ d ∈ m.divisors, d : ℕ):ℚ)/(m:ℚ)).den=3^a*7^b*31^c := by
  simpa only [ArithmeticFunction.sigma_one_apply] using full_3_7_31 a b c

#print axioms full_3_7_31
#print axioms full_3_7_31_divisors
end Triple3731
