import Mathlib.Tactic

namespace GcdLoop

/-- Two additions at consecutive counters starting with an even counter
make the value even at the next even counter. The second even counter
cannot also have a coprime addition. -/
theorem no_even_two_apart (C i R : ℕ) (hi : 2 ∣ i)
    (h : C.gcd i = 1) :
    ¬ ((C+i+R+(i+1)+R).gcd (i+2) = 1) := by
  intro hh
  have hC : ¬ 2 ∣ C := by
    intro hc
    have hd := Nat.dvd_gcd hc hi
    rw [h] at hd
    omega
  have h2 : 2 ∣ C+i+R+(i+1)+R := by omega
  have hi2 : 2 ∣ i+2 := by omega
  have hd := Nat.dvd_gcd h2 hi2
  rw [hh] at hd
  omega

/-- No four consecutive additions in the original gcd recurrence.
In each block of four counters, there are two even counters two apart. -/
theorem no_four_adds (C i R : ℕ)
    (h0 : C.gcd i = 1)
    (h1 : (C+i+R).gcd (i+1) = 1)
    (h2 : (C+i+R+(i+1)+R).gcd (i+2) = 1)
    (h3 : (C+i+R+(i+1)+R+(i+2)+R).gcd (i+3) = 1) : False := by
  by_cases hi : 2 ∣ i
  · exact no_even_two_apart C i R hi h0 h2
  · have he : 2 ∣ i+1 := by omega
    exact no_even_two_apart (C+i+R) (i+1) R he h1 h3

/-- The reduced denominator of a rational shadow cannot lose a factor
during division by a positive integer. This formulation does not
require constructing rationals or proving the output is reduced. -/
theorem denominator_dvd_of_division {a q a' q' g : ℕ}
    (hc : a.Coprime q) (he : a*q' = a'*g*q) :
    q ∣ q' := by
  have h : q ∣ a*q' := by rw [he]; exact dvd_mul_left q (a'*g)
  exact hc.symm.dvd_of_dvd_mul_left h

/-- A common exact rational shadow defect is preserved by an add
when its denominator is unchanged. -/
theorem shadow_add (a q S D E : ℤ) (h : a*D-q*S=E) :
    (a+q)*D-q*(S+D)=E := by linarith

/-- If a shadow is divided by g and reduced by a factor h,
both its denominator and integer defect scale by the same ratio. -/
theorem shadow_div (a q S D E a' q' g h : ℤ)
    (he : a*D-q*S=E) (ha : h*a'=a) (hq : h*q'=g*q) :
    h*(a'*(g*D)-q'*S)=g*E := by
  calc
    _ = (h*a')*(g*D)-(h*q')*S := by ring
    _ = g*E := by rw [ha,hq,← he]; ring

end GcdLoop
#print axioms GcdLoop.no_four_adds
#print axioms GcdLoop.denominator_dvd_of_division
#print axioms GcdLoop.shadow_add
#print axioms GcdLoop.shadow_div

namespace GcdLoop

/-- A shadow denominator grows by any factor of a divisor that already
divides its old denominator. This applies repeatedly to powers of two. -/
theorem denominator_grows {a q a' q' g d : ℕ}
    (hc : a.Coprime q) (hdq : d ∣ q) (hdg : d ∣ g)
    (he : a*q' = a'*g*q) :
    d*q ∣ q' := by
  have hcop : a.Coprime (d*q) := Nat.coprime_mul_iff_right.mpr
    ⟨hc.of_dvd_right hdq,hc⟩
  have h : d*q ∣ a*q' := by
    rw [he]
    obtain ⟨k,hk⟩ := hdg
    exact ⟨a'*k,by rw [hk]; ring⟩
  exact hcop.symm.dvd_of_dvd_mul_left h

/-- The symbolic integer coordinates a,w give an affine relation to the
projected counter. The additive step maintains that relation. -/
theorem coord_add (q C i R a w : ℤ)
    (h : q*C=(i+R-1)*a-w) :
    q*(C+i+R)=(i+R)*(a+q)-(w+a) := by linarith

/-- The division step maintains that relation when all three coordinates
are divisible by the same positive factor. -/
theorem coord_div (q C i R a w g C' a' w' : ℤ)
    (hg : 0 < g) (h : q*C=(i+R-1)*a-w)
    (ha : g*a'=a) (hw : g*w'=w+a) (hC : g*C'=C) :
    q*C'=(i+R)*a'-w' := by
  have e : g*(q*C')=g*((i+R)*a'-w') := by
    calc
      g*(q*C') = q*C := by rw [← hC]; ring
      _ = (i+R-1)*a-w := h
      _ = (i+R)*a-(w+a) := by ring
      _ = g*((i+R)*a'-w') := by rw [← hw,← ha]; ring
  exact mul_left_cancel₀ (ne_of_gt hg) e

/-- For primes disjoint from the shadow denominator, the gcd test is
entirely a congruence on the affine offset and the counter. -/
theorem offset_dvd (q C i a b g : ℤ) (hc : IsCoprime q g)
    (hi : g ∣ i) (he : q*C=i*a+b) :
    g ∣ C ↔ g ∣ b := by
  have hia : g ∣ i*a := dvd_mul_of_dvd_left hi a
  constructor
  · intro h
    have hq : g ∣ q*C := dvd_mul_of_dvd_right h q
    rw [he] at hq
    have hsub := dvd_sub hq hia
    simpa using hsub
  · intro h
    have hq : g ∣ q*C := by rw [he]; exact dvd_add hia h
    exact hc.symm.dvd_of_dvd_mul_left hq

end GcdLoop
#print axioms GcdLoop.denominator_grows
#print axioms GcdLoop.coord_add
#print axioms GcdLoop.coord_div
#print axioms GcdLoop.offset_dvd
