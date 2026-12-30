-- Verified elementary turning-point and mediant lemmas.
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega

namespace ChessboardHelper

private theorem turn_aux {ι : Type*} [LinearOrder ι]
    (f : ι → ℚ) {p q r s : ι} (hpq : p<q) (hrs : r<s)
    (hpr : p≤r) (hup : 1≤f q-f p) (hdown : 1≤f r-f s) :
    ∃ x y z : ι, x<y ∧ y<z ∧
      ((1≤f y-f x ∧ 1≤f y-f z) ∨
       (1≤f x-f y ∧ 1≤f z-f y)) := by
  by_cases hqs : q≤s
  · by_cases hf : f r≤f q
    · have h' : q<s := by
        rcases lt_or_eq_of_le hqs with hh|hh
        · exact hh
        · subst s; linarith
      exact ⟨p,q,s,hpq,h',Or.inl ⟨hup,by linarith⟩⟩
    · have hf' : f q < f r := lt_of_not_ge hf
      have h' : p<r := by
        rcases lt_or_eq_of_le hpr with hh|hh
        · exact hh
        · subst r; linarith
      exact ⟨p,r,s,h',hrs,Or.inl ⟨by linarith,hdown⟩⟩
  · have hsq : s<q := lt_of_not_ge hqs
    by_cases hf : f p≤f s
    · have h' : p<r := by
        rcases lt_or_eq_of_le hpr with hh|hh
        · exact hh
        · subst r; linarith
      exact ⟨p,r,s,h',hrs,Or.inl ⟨by linarith,hdown⟩⟩
    · have hf' : f s < f p := lt_of_not_ge hf
      exact ⟨r,s,q,hrs,hsq,Or.inr ⟨hdown,by linarith⟩⟩

theorem rise_and_fall_turn {ι : Type*} [LinearOrder ι]
    (f : ι → ℚ) {p q r s : ι} (hpq : p<q) (hrs : r<s)
    (hup : 1≤f q-f p) (hdown : 1≤f r-f s) :
    ∃ x y z : ι, x<y ∧ y<z ∧
      ((1≤f y-f x ∧ 1≤f y-f z) ∨
       (1≤f x-f y ∧ 1≤f z-f y)) := by
  by_cases hpr : p≤r
  · exact turn_aux f hpq hrs hpr hup hdown
  · obtain ⟨x,y,z,hxy,hyz,H⟩ := turn_aux (fun i => -f i)
      hrs hpq (le_of_lt (lt_of_not_ge hpr)) (by linarith) (by linarith)
    refine ⟨x,y,z,hxy,hyz,?_⟩
    rcases H with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · right; constructor <;> linarith
    · left; constructor <;> linarith

theorem mediant_cross {a b c d : ℤ} (h : a*d < c*b) :
    a*(b+d) < (a+c)*b ∧ (a+c)*d < c*(b+d) := by
  constructor <;> nlinarith

theorem mediant_in_unit {a b c d : ℤ}
    (_hb : 0<b) (_hd : 0<d) (ha₁ : 0≤a) (ha₂ : a≤b)
    (hc₁ : 0≤c) (hc₂ : c≤d) (h : a*d<c*b) :
    0<a+c ∧ a+c<b+d := by
  constructor
  · by_contra! hn
    have ha : a=0 := by omega
    have hc : c=0 := by omega
    subst a; subst c; omega
  · by_contra! hn
    have ha : a=b := by omega
    have hc : c=d := by omega
    subst a; subst c; nlinarith

theorem monotone_turn_det {dx₁ dy₁ dx₂ dy₂ : ℤ} {u : ℚ}
    (hL₁ : 0 ≤ dx₁+dy₁) (hL₂ : 0 ≤ dx₂+dy₂)
    (h : (1 ≤ u*((dx₁+dy₁:ℤ):ℚ)-(dy₁:ℚ) ∧
           u*((dx₂+dy₂:ℤ):ℚ)-(dy₂:ℚ) ≤ -1) ∨
         (u*((dx₁+dy₁:ℤ):ℚ)-(dy₁:ℚ) ≤ -1 ∧
          1 ≤ u*((dx₂+dy₂:ℤ):ℚ)-(dy₂:ℚ))) :
    dx₁+dy₁+dx₂+dy₂ ≤ |dx₁*dy₂-dy₁*dx₂| := by
  let l₁ : ℚ := ((dx₁+dy₁:ℤ):ℚ)
  let l₂ : ℚ := ((dx₂+dy₂:ℤ):ℚ)
  let f₁ : ℚ := u*l₁-(dy₁:ℚ)
  let f₂ : ℚ := u*l₂-(dy₂:ℚ)
  have hl₁ : 0≤l₁ := by dsimp [l₁]; exact_mod_cast hL₁
  have hl₂ : 0≤l₂ := by dsimp [l₂]; exact_mod_cast hL₂
  have hid : ((dx₁*dy₂-dy₁*dx₂:ℤ):ℚ) = l₂*f₁-l₁*f₂ := by
    dsimp [l₁,l₂,f₁,f₂]
    push_cast
    ring
  have H : (1≤f₁ ∧ f₂≤-1) ∨ (f₁≤-1 ∧ 1≤f₂) := h
  have hq : l₁+l₂ ≤ |((dx₁*dy₂-dy₁*dx₂:ℤ):ℚ)| := by
    rw [hid]
    rcases H with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have a := mul_le_mul_of_nonneg_left h1 hl₂
      have b := mul_le_mul_of_nonneg_left h2 hl₁
      exact le_trans (by linarith) (le_abs_self _)
    · have a := mul_le_mul_of_nonneg_left h1 hl₂
      have b := mul_le_mul_of_nonneg_left h2 hl₁
      exact le_trans (by linarith) (neg_le_abs _)
  dsimp [l₁,l₂] at hq
  have hi : dx₁+dy₁+(dx₂+dy₂) ≤ |dx₁*dy₂-dy₁*dx₂| := by exact_mod_cast hq
  simpa only [add_assoc] using hi

end ChessboardHelper
#print axioms ChessboardHelper.rise_and_fall_turn
#print axioms ChessboardHelper.mediant_cross
#print axioms ChessboardHelper.mediant_in_unit
#print axioms ChessboardHelper.monotone_turn_det
