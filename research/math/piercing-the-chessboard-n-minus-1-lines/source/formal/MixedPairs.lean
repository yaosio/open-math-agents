-- Standalone integer mixed-sign triple obstruction.
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace ChessboardMixed

private theorem prod_bounds {a b c d : ℤ}
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d) :
    a+b≤a*d+b*c ∧ c+d≤a*d+b*c ∧
    a+b+c+d-2≤a*d+b*c := by
  have h1 := mul_nonneg (show 0≤a-1 by omega) (show 0≤d-1 by omega)
  have h2 := mul_nonneg (show 0≤b-1 by omega) (show 0≤c-1 by omega)
  have h3 := mul_le_mul_of_nonneg_left hd (show 0≤a by omega)
  have h4 := mul_le_mul_of_nonneg_left hc (show 0≤b by omega)
  have h5 := mul_le_mul_of_nonneg_right ha (show 0≤d by omega)
  have h6 := mul_le_mul_of_nonneg_right hb (show 0≤c by omega)
  constructor
  · nlinarith
  constructor <;> nlinarith

private theorem abs_sub_reduction {a b : ℤ} (ha : 1≤a) (hb : 1≤b) :
    |a-b|≤a+b-2 := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    omega
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    omega

theorem mixed_vector_bad {x y u v : ℤ} (hxy : 0<x*y) (huv : u*v<0) :
    |x|+|y|≤ |x*v-y*u| ∧ |u|+|v|≤ |x*v-y*u| ∧
     |x-u|+|y-v|≤ |x*v-y*u| := by
  rcases mul_pos_iff.mp hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;>
    rcases mul_neg_iff.mp huv with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · -- x,y,u positive, v negative
    have H := prod_bounds (a:=x) (b:=y) (c:=u) (d:=-v)
      (by omega) (by omega) (by omega) (by omega)
    have hd : x*v-y*u≤0 := by
      have h1:=mul_nonpos_of_nonneg_of_nonpos hx.le hv.le
      have h2:=mul_nonneg hy.le hu.le
      linarith
    have hyv : 0≤y-v := by omega
    rw [abs_of_pos hx,abs_of_pos hy,abs_of_pos hu,abs_of_neg hv,
        abs_of_nonpos hd,abs_of_nonneg hyv]
    have hxu := abs_sub_reduction (a:=x) (b:=u) (by omega) (by omega)
    constructor
    · nlinarith [H.1]
    constructor <;> nlinarith [H.2.1,H.2.2]
  · -- x,y positive, u negative, v positive
    have H := prod_bounds (a:=x) (b:=y) (c:=-u) (d:=v)
      (by omega) (by omega) (by omega) (by omega)
    have hd : 0≤x*v-y*u := by
      have h1:=mul_nonneg hx.le hv.le
      have h2:=mul_nonpos_of_nonneg_of_nonpos hy.le hu.le
      linarith
    have hxu : 0≤x-u := by omega
    rw [abs_of_pos hx,abs_of_pos hy,abs_of_neg hu,abs_of_pos hv,
        abs_of_nonneg hd,abs_of_nonneg hxu]
    have hyv := abs_sub_reduction (a:=y) (b:=v) (by omega) (by omega)
    constructor
    · nlinarith [H.1]
    constructor <;> nlinarith [H.2.1,H.2.2]
  · -- x,y negative, u positive, v negative
    have H := prod_bounds (a:=-x) (b:=-y) (c:=u) (d:=-v)
      (by omega) (by omega) (by omega) (by omega)
    have hd : 0≤x*v-y*u := by
      have h1:=mul_nonneg_of_nonpos_of_nonpos hx.le hv.le
      have h2:=mul_nonpos_of_nonpos_of_nonneg hy.le hu.le
      linarith
    have hxu : x-u≤0 := by omega
    rw [abs_of_neg hx,abs_of_neg hy,abs_of_pos hu,abs_of_neg hv,
        abs_of_nonneg hd,abs_of_nonpos hxu]
    have hyv := abs_sub_reduction (a:=-y) (b:=-v) (by omega) (by omega)
    rw [show -y - -v = -(y-v) by ring,abs_neg] at hyv
    constructor
    · nlinarith [H.1]
    constructor <;> nlinarith [H.2.1,H.2.2]
  · -- x,y,u negative, v positive
    have H := prod_bounds (a:=-x) (b:=-y) (c:=-u) (d:=v)
      (by omega) (by omega) (by omega) (by omega)
    have hd : x*v-y*u≤0 := by
      have h1:=mul_nonpos_of_nonpos_of_nonneg hx.le hv.le
      have h2:=mul_nonneg_of_nonpos_of_nonpos hy.le hu.le
      linarith
    have hyv : y-v≤0 := by omega
    rw [abs_of_neg hx,abs_of_neg hy,abs_of_neg hu,abs_of_pos hv,
        abs_of_nonpos hd,abs_of_nonpos hyv]
    have hxu := abs_sub_reduction (a:=-x) (b:=-u) (by omega) (by omega)
    rw [show -x - -u = -(x-u) by ring,abs_neg] at hxu
    constructor
    · nlinarith [H.1]
    constructor <;> nlinarith [H.2.1,H.2.2]

abbrev Pt := ℤ × ℤ

def sharesCoord (p q : Pt) : Prop := p.1=q.1 ∨ p.2=q.2

/-- A point distinct from the ends of a strict diagonal can share a
coordinate with both only if it is one of the other rectangle corners. -/
theorem cross_corner {p q r : Pt}
    (hpx : p.1≠q.1) (hpy : p.2≠q.2)
    (hrp : sharesCoord r p) (hrq : sharesCoord r q) :
    r=(p.1,q.2) ∨ r=(q.1,p.2) := by
  rcases hrp with hx|hy <;> rcases hrq with hx'|hy'
  · exact False.elim (hpx (hx.symm.trans hx'))
  · left
    exact Prod.ext hx hy'
  · right
    exact Prod.ext hx' hy
  · exact False.elim (hpy (hy.symm.trans hy'))

theorem cross_rectangle {p q r s : Pt}
    (hpx : p.1≠q.1) (hpy : p.2≠q.2)
    (hrp : sharesCoord r p) (hrq : sharesCoord r q)
    (hsp : sharesCoord s p) (hsq : sharesCoord s q)
    (hrs : r≠s) :
    (r=(p.1,q.2) ∧ s=(q.1,p.2)) ∨
    (r=(q.1,p.2) ∧ s=(p.1,q.2)) := by
  rcases cross_corner hpx hpy hrp hrq with h | h <;>
    rcases cross_corner hpx hpy hsp hsq with h' | h'
  · exact False.elim (hrs (h.trans h'.symm))
  · exact Or.inl ⟨h,h'⟩
  · exact Or.inr ⟨h,h'⟩
  · exact False.elim (hrs (h.trans h'.symm))

/-- Positive integral sides make the rectangle's corner determinant
an obstruction unless at least one side has length one. -/
theorem rectangle_thin_iff {a b : ℤ} (ha : 1≤a) (hb : 1≤b) :
    a*b<a+b ↔ a=1 ∨ b=1 := by
  constructor
  · intro h
    by_contra! hab
    have h1 : 0≤a-2 := by omega
    have h2 : 0≤b-2 := by omega
    have h3 := mul_nonneg h1 h2
    nlinarith
  · rintro (rfl|rfl) <;> simp

def sgn (p q : Pt) : ℤ := (q.1-p.1)*(q.2-p.2)
def det (p q r : Pt) : ℤ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
def dist (p q : Pt) : ℤ := |q.1-p.1|+|q.2-p.2|
def Bad (p q r : Pt) : Prop :=
  0< |det p q r| ∧ dist p q≤ |det p q r| ∧ dist p r≤ |det p q r| ∧
    dist q r≤ |det p q r|

theorem sgn_symm (p q : Pt) : sgn p q=sgn q p := by
  unfold sgn; ring

theorem mixed_at_bad {p q r : Pt} (hpq : 0<sgn p q) (hpr : sgn p r<0) :
    Bad p q r := by
  have H := mixed_vector_bad hpq hpr
  have hpos : 0< |det p q r| := by
    have hx : q.1-p.1 ≠ 0 := by
      intro e
      unfold sgn at hpq
      rw [e,zero_mul] at hpq
      omega
    have ha : 0< |q.1-p.1| := abs_pos.mpr hx
    have h1 := H.1
    change |q.1-p.1|+|q.2-p.2|≤ |det p q r| at h1
    linarith [abs_nonneg (q.2-p.2)]
  have hd : dist q r=|(q.1-p.1)-(r.1-p.1)|+|(q.2-p.2)-(r.2-p.2)| := by
    unfold dist
    rw [show (q.1-p.1)-(r.1-p.1)=-(r.1-q.1) by ring,
      show (q.2-p.2)-(r.2-p.2)=-(r.2-q.2) by ring,abs_neg,abs_neg]
  exact ⟨hpos,H.1,H.2.1,by rw [hd]; exact H.2.2⟩

/-- If no bad triple occurs, every cross-pair between a rising and falling
pair must share a coordinate. -/
theorem cross_share {S : Finset Pt}
    (hno : ∀ p∈S, ∀ q∈S, ∀ r∈S, ¬ Bad p q r)
    {p q r s : Pt} (hp : p∈S) (hq : q∈S) (hr : r∈S) (hs : s∈S)
    (hpq : 0<sgn p q) (hrs : sgn r s<0) : sharesCoord p r := by
  rcases lt_trichotomy (sgn p r) 0 with h|h|h
  · exact False.elim (hno p hp q hq r hr (mixed_at_bad hpq h))
  · unfold sgn at h
    rcases mul_eq_zero.mp h with h|h
    · left; omega
    · right; omega
  · have h' : 0<sgn r p := by rwa [←sgn_symm p r]
    exact False.elim (hno r hr p hp s hs (mixed_at_bad h' hrs))

theorem no_bad_mixed_rectangle {S : Finset Pt}
    (hno : ∀ p∈S, ∀ q∈S, ∀ r∈S, ¬ Bad p q r)
    {p q r s : Pt} (hp : p∈S) (hq : q∈S) (hr : r∈S) (hs : s∈S)
    (hpx : p.1<q.1) (hpy : p.2<q.2) (hrs : sgn r s<0) :
    (r=(p.1,q.2) ∧ s=(q.1,p.2) ∨
      r=(q.1,p.2) ∧ s=(p.1,q.2)) ∧
    (q.1-p.1=1 ∨ q.2-p.2=1) := by
  have hpq : 0<sgn p q := mul_pos (sub_pos.mpr hpx) (sub_pos.mpr hpy)
  have hqp : 0<sgn q p := by rwa [sgn_symm q p]
  have hsr : sgn s r<0 := by rwa [sgn_symm s r]
  have hpr := cross_share hno hp hq hr hs hpq hrs
  have hps := cross_share hno hp hq hs hr hpq hsr
  have hqr := cross_share hno hq hp hr hs hqp hrs
  have hqs := cross_share hno hq hp hs hr hqp hsr
  have symm (a b : Pt) (h : sharesCoord a b) : sharesCoord b a := by
    rcases h with h|h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hne : r≠s := by
    intro h
    subst s
    simp [sgn] at hrs
  have H := cross_rectangle hpx.ne hpy.ne (symm _ _ hpr) (symm _ _ hqr)
    (symm _ _ hps) (symm _ _ hqs) hne
  refine ⟨H,?_⟩
  have ha : 1≤q.1-p.1 := by omega
  have hb : 1≤q.2-p.2 := by omega
  apply (rectangle_thin_iff ha hb).1
  by_contra! Hbig
  have hab : 0<(q.1-p.1)*(q.2-p.2) := hpq
  have ha' : 0≤q.1-p.1 := by omega
  have hb' : 0≤q.2-p.2 := by omega
  have hna : p.1-q.1≤0 := by omega
  have hnb : p.2-q.2≤0 := by omega
  rcases H with ⟨hrc,hsc⟩ | ⟨hrc,hsc⟩
  · apply hno p hp q hq r hr
    rw [hrc, Bad, det, dist, dist, dist]
    simp only [sub_self,mul_zero,sub_zero,abs_zero,zero_add,add_zero]
    rw [abs_of_pos hab,abs_of_nonneg ha',abs_of_nonneg hb',abs_of_nonpos hna]
    exact ⟨hab,by omega,by omega,by omega⟩
  · apply hno p hp q hq r hr
    rw [hrc, Bad, det, dist, dist, dist]
    simp only [sub_self,mul_zero,zero_sub,abs_neg,abs_zero,zero_add,add_zero]
    rw [mul_comm (q.2-p.2) (q.1-p.1), abs_of_pos hab,abs_of_nonneg ha',abs_of_nonneg hb',abs_of_nonpos hnb]
    exact ⟨hab,by omega,by omega,by omega⟩

end ChessboardMixed
#print axioms ChessboardMixed.mixed_vector_bad

#print axioms ChessboardMixed.cross_rectangle
#print axioms ChessboardMixed.rectangle_thin_iff

#print axioms ChessboardMixed.no_bad_mixed_rectangle
