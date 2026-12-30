-- Exact integer obstruction for bounded-normal line covers (LTS R1.H2).
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ChessboardInt

/-- For two edge vectors from an extremal projected point, with intermediate
projection P and total projection width W, area times L1 normal ≤ W times
a common bound for the two L1 edge lengths incident to the intermediate point. -/
theorem ordered_det_width {a b x y u v P W E : ℤ}
    (hP : P = a*x+b*y) (hW : W = a*u+b*v)
    (hP0 : 0 ≤ P) (hPW : P ≤ W)
    (hE₁ : |x| + |y| ≤ E)
    (hE₂ : |x-u| + |y-v| ≤ E) :
    (|a|+|b|)*|x*v-y*u| ≤ W*E := by
  have hWP : 0 ≤ W-P := sub_nonneg.mpr hPW
  have ha : a*(x*v-y*u) = -((W-P)*y + P*(y-v)) := by
    rw [hP,hW]
    ring
  have hb : b*(x*v-y*u) = (W-P)*x + P*(x-u) := by
    rw [hP,hW]
    ring
  have hab : |a*(x*v-y*u)| ≤ (W-P)*|y| + P*|y-v| := by
    rw [ha,abs_neg]
    calc
      |(W-P)*y + P*(y-v)| ≤ |(W-P)*y| + |P*(y-v)| := abs_add_le _ _
      _ = (W-P)*|y| + P*|y-v| := by
        simp only [abs_mul,abs_of_nonneg hWP,abs_of_nonneg hP0]
  have hbb : |b*(x*v-y*u)| ≤ (W-P)*|x| + P*|x-u| := by
    rw [hb]
    calc
      |(W-P)*x + P*(x-u)| ≤ |(W-P)*x| + |P*(x-u)| := abs_add_le _ _
      _ = (W-P)*|x| + P*|x-u| := by
        simp only [abs_mul,abs_of_nonneg hWP,abs_of_nonneg hP0]
  calc
    (|a|+|b|)*|x*v-y*u| =
      |a*(x*v-y*u)|+|b*(x*v-y*u)| := by simp only [abs_mul,add_mul]
    _ ≤ ((W-P)*|y| + P*|y-v|) + ((W-P)*|x| + P*|x-u|) := add_le_add hab hbb
    _ = (W-P)*(|x|+|y|) + P*(|x-u|+|y-v|) := by ring
    _ ≤ (W-P)*E + P*E := add_le_add
        (mul_le_mul_of_nonneg_left hE₁ hWP) (mul_le_mul_of_nonneg_left hE₂ hP0)
    _ = W*E := by ring

abbrev Pt := ℤ × ℤ
def det3 (p q r : Pt) : ℤ :=
  (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
def dist1 (p q : Pt) : ℤ := |p.1-q.1|+|p.2-q.2|
def proj (a b : ℤ) (p : Pt) : ℤ := a*p.1+b*p.2

theorem dist1_symm (p q : Pt) : dist1 p q = dist1 q p := by
  unfold dist1
  rw [abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2]
theorem det3_swap_last (p q r : Pt) : det3 p q r = -det3 p r q := by
  unfold det3
  ring
theorem det3_swap_first (p q r : Pt) : det3 p q r = -det3 q p r := by
  unfold det3
  ring
theorem det3_cyclic (p q r : Pt) : det3 p q r = det3 q r p := by
  unfold det3
  ring

theorem ordered_projection_det {a b E : ℤ} {p q r : Pt}
    (hn : 0< |a|+|b|) (hE : 0<E)
    (hpq : proj a b p ≤ proj a b q)
    (hqr : proj a b q ≤ proj a b r)
    (hWidth : proj a b r-proj a b p< |a|+|b|)
    (hd1 : dist1 q p ≤ E) (hd2 : dist1 q r ≤ E) :
    |det3 p q r| < E := by
  let P := proj a b q-proj a b p
  let W := proj a b r-proj a b p
  have hP : P=a*(q.1-p.1)+b*(q.2-p.2) := by dsimp [P,proj];ring
  have hW : W=a*(r.1-p.1)+b*(r.2-p.2) := by dsimp [W,proj];ring
  have hP0 : 0≤P := sub_nonneg.mpr hpq
  have hPW : P≤W := by dsimp [P,W]; linarith
  have hd2' : |(q.1-p.1)-(r.1-p.1)|+|(q.2-p.2)-(r.2-p.2)|≤E := by
    rw [show (q.1-p.1)-(r.1-p.1)=q.1-r.1 by ring,
        show (q.2-p.2)-(r.2-p.2)=q.2-r.2 by ring]
    exact hd2
  have hb : (|a|+|b|)*|det3 p q r| ≤ W*E :=
    ordered_det_width hP hW hP0 hPW hd1 hd2'
  have hc : W*E < (|a|+|b|)*E := mul_lt_mul_of_pos_right hWidth hE
  exact lt_of_mul_lt_mul_left (hb.trans_lt hc) (le_of_lt hn)

/-- Every admissible integer-width trace obeys the area obstruction, without
constructing an affine line or introducing any real numbers. -/
theorem arbitrary_projection_det {a b E : ℤ} {p q r : Pt}
    (hn : 0< |a|+|b|) (hE : 0<E)
    (hW : ∀ z ∈ ({p,q,r}:Finset Pt), ∀ w ∈ ({p,q,r}:Finset Pt),
      proj a b z-proj a b w< |a|+|b|)
    (hpq : dist1 p q≤E) (hpr : dist1 p r≤E) (hqr : dist1 q r≤E) :
    |det3 p q r|<E := by
  have hqp : dist1 q p≤E := by rwa [dist1_symm]
  have hrp : dist1 r p≤E := by rwa [dist1_symm]
  have hrq : dist1 r q≤E := by rwa [dist1_symm]
  rcases le_total (proj a b p) (proj a b q) with apq | aqp
  · rcases le_total (proj a b q) (proj a b r) with aqr | arq
    · exact ordered_projection_det hn hE apq aqr (hW r (by simp) p (by simp)) hqp hqr
    · rcases le_total (proj a b p) (proj a b r) with apr | arp
      · have H := ordered_projection_det hn hE apr arq (hW q (by simp) p (by simp)) hrp hrq
        rw [det3_swap_last p r q, abs_neg] at H
        exact H
      · have H := ordered_projection_det hn hE arp apq (hW q (by simp) r (by simp)) hpr hpq
        rwa [det3_cyclic r p q] at H
  · rcases le_total (proj a b p) (proj a b r) with apr | arp
    · have H := ordered_projection_det hn hE aqp apr (hW r (by simp) q (by simp)) hpq hpr
      rw [det3_swap_first q p r, abs_neg] at H
      exact H
    · rcases le_total (proj a b q) (proj a b r) with aqr | arq
      · have H := ordered_projection_det hn hE aqr arp (hW p (by simp) q (by simp)) hrq hrp
        rw [det3_cyclic q r p,det3_cyclic r p q] at H
        exact H
      · have H := ordered_projection_det hn hE arq aqp (hW p (by simp) r (by simp)) hqr hqp
        rw [det3_swap_last r q p,abs_neg,det3_cyclic r p q] at H
        exact H

/-- Form of the result usable directly with the bounded-integer-width
hypothesis of the chessboard reduction, without its numerical normal bound. -/
theorem h2_triangle_forbidden {S : Finset (ℕ × ℕ)} {A B : ℤ}
    (hAB : 0 < |A|+|B|)
    (hS : ∀ p ∈ S, ∀ q ∈ S,
      A*((p.1:ℤ)-q.1)+B*((p.2:ℤ)-q.2)< |A|+|B|)
    {p q r : ℕ × ℕ} (hp : p∈S) (hq : q∈S) (hr : r∈S)
    {E : ℤ} (hE : 0<E)
    (hpq : dist1 ((p.1:ℤ),(p.2:ℤ)) ((q.1:ℤ),(q.2:ℤ))≤E)
    (hpr : dist1 ((p.1:ℤ),(p.2:ℤ)) ((r.1:ℤ),(r.2:ℤ))≤E)
    (hqr : dist1 ((q.1:ℤ),(q.2:ℤ)) ((r.1:ℤ),(r.2:ℤ))≤E) :
    |det3 ((p.1:ℤ),(p.2:ℤ)) ((q.1:ℤ),(q.2:ℤ)) ((r.1:ℤ),(r.2:ℤ))|<E := by
  have hcast (i j : ℕ × ℕ) (hi:i∈S) (hj:j∈S) :
      proj A B ((i.1:ℤ),(i.2:ℤ))-proj A B ((j.1:ℤ),(j.2:ℤ))< |A|+|B| := by
    have h := hS i hi j hj
    unfold proj
    dsimp
    linarith only [h]
  apply arbitrary_projection_det hAB hE _ hpq hpr hqr
  intro z hz w hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz hw
  rcases hz with hz | hz | hz <;> rcases hw with hw | hw | hw <;>
    subst z <;> subst w <;> exact hcast _ _ (by assumption) (by assumption)

/-- Two pairs with opposite diagonal signs cannot fit one integer strip.
This is stronger than only forbidding the four corners of a rectangle. -/
theorem opposed_pairs_forbid_width {A B dx dy ux uy : ℤ}
    (_hn : 0< |A|+|B|) (hdx : 1≤dx) (hdy : 1≤dy)
    (hux : 1≤ux) (huy : 1≤uy)
    (h₁ : |A*dx+B*dy|< |A|+|B|)
    (h₂ : |A*ux-B*uy|< |A|+|B|) : False := by
  rcases le_total 0 A with ha | ha <;> rcases le_total 0 B with hb | hb
  · have hx := mul_le_mul_of_nonneg_left hdx ha
    have hy := mul_le_mul_of_nonneg_left hdy hb
    simp only [mul_one] at hx hy
    rw [abs_of_nonneg ha, abs_of_nonneg hb] at h₁
    have hz := le_abs_self (A*dx+B*dy)
    linarith
  · have hx := mul_le_mul_of_nonneg_left hux ha
    have hy := mul_le_mul_of_nonpos_left huy hb
    simp only [mul_one] at hx hy
    rw [abs_of_nonneg ha, abs_of_nonpos hb] at h₂
    have hz := le_abs_self (A*ux-B*uy)
    linarith
  · have hx := mul_le_mul_of_nonpos_left hux ha
    have hy := mul_le_mul_of_nonneg_left huy hb
    simp only [mul_one] at hx hy
    rw [abs_of_nonpos ha, abs_of_nonneg hb] at h₂
    have hz := neg_le_abs (A*ux-B*uy)
    linarith
  · have hx := mul_le_mul_of_nonpos_left hdx ha
    have hy := mul_le_mul_of_nonpos_left hdy hb
    simp only [mul_one] at hx hy
    rw [abs_of_nonpos ha, abs_of_nonpos hb] at h₁
    have hz := neg_le_abs (A*dx+B*dy)
    linarith

theorem h2_abs_pair {S : Finset (ℕ × ℕ)} {A B : ℤ}
    (hS : ∀ p ∈ S, ∀ q ∈ S,
      A*((p.1:ℤ)-q.1)+B*((p.2:ℤ)-q.2)< |A|+|B|)
    {p q : ℕ × ℕ} (hp : p∈S) (hq : q∈S) :
    |A*((q.1:ℤ)-p.1)+B*((q.2:ℤ)-p.2)|< |A|+|B| := by
  rw [abs_lt]
  have h1 := hS p hp q hq
  have h2 := hS q hq p hp
  constructor <;> linarith

/-- H2 cannot admit a pair increasing on both coordinates together with an
increasing/decreasing pair. This forbids all axis-aligned rectangles. -/
theorem h2_opposed_pairs {S : Finset (ℕ × ℕ)} {A B : ℤ}
    (hAB : 0< |A|+|B|)
    (hS : ∀ p ∈ S, ∀ q ∈ S,
      A*((p.1:ℤ)-q.1)+B*((p.2:ℤ)-q.2)< |A|+|B|)
    {p q r s : ℕ × ℕ} (hp : p∈S) (hq : q∈S) (hr : r∈S) (hs : s∈S)
    (hpx : p.1<q.1) (hpy : p.2<q.2)
    (hrx : r.1<s.1) (hry : s.2<r.2) : False := by
  have hdx : (1:ℤ)≤(q.1:ℤ)-p.1 := by omega
  have hdy : (1:ℤ)≤(q.2:ℤ)-p.2 := by omega
  have hux : (1:ℤ)≤(s.1:ℤ)-r.1 := by omega
  have huy : (1:ℤ)≤(r.2:ℤ)-s.2 := by omega
  have h1 := h2_abs_pair hS hp hq
  have h2 := h2_abs_pair hS hr hs
  have he : A*((s.1:ℤ)-r.1)-B*((r.2:ℤ)-s.2)=
      A*((s.1:ℤ)-r.1)+B*((s.2:ℤ)-r.2) := by ring
  exact opposed_pairs_forbid_width hAB hdx hdy hux huy h1 (by rwa [he])

end ChessboardInt
#print axioms ChessboardInt.h2_triangle_forbidden
#print axioms ChessboardInt.h2_opposed_pairs
#print axioms ChessboardInt.ordered_det_width
