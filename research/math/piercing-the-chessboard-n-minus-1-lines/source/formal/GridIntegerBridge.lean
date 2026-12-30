-- Exact hypergraph obstruction equivalence for finite integer grid centers.
-- Does not prove the chromatic lower bound n-1.
import MixedPairs
import MonotoneCuts
import IntegerDeterminant

namespace ChessboardGrid
open ChessboardMixed

def WidthGood (n : ℕ) (S : Finset Pt) : Prop :=
  ∃ A B : ℤ, 0 < |A|+|B| ∧ |A|+|B|≤4*(n:ℤ) ∧
    ∀ p∈S, ∀ q∈S, A*(p.1-q.1)+B*(p.2-q.2)< |A|+|B|

def NoBad (S : Finset Pt) : Prop :=
  ∀ p∈S, ∀ q∈S, ∀ r∈S, ¬ Bad p q r

def ThinRect (S : Finset Pt) : Prop :=
  ∃ p∈S, ∃ q∈S, p.1<q.1 ∧ p.2<q.2 ∧
    (p.1,q.2)∈S ∧ (q.1,p.2)∈S ∧ (q.1-p.1=1 ∨ q.2-p.2=1)

theorem one_sign {S : Finset Pt} (hno : NoBad S) (hthin : ¬ ThinRect S) :
    (∀ p∈S, ∀ q∈S, 0≤sgn p q) ∨
    (∀ p∈S, ∀ q∈S, sgn p q≤0) := by
  by_cases hr : ∃ p∈S, ∃ q∈S, 0<sgn p q
  · left
    obtain ⟨p,hp,q,hq,hpq⟩ := hr
    have h' (p q : Pt) (hp : p∈S) (hq:q∈S)
        (hx:p.1<q.1) (hy:p.2<q.2) :
        ∀ r∈S, ∀ s∈S, 0≤sgn r s := by
      intro r hr s hs
      by_contra! h
      obtain ⟨hcorn,hside⟩ := no_bad_mixed_rectangle hno hp hq hr hs hx hy h
      apply hthin
      rcases hcorn with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact ⟨p,hp,q,hq,hx,hy,h₁ ▸ hr,h₂ ▸ hs,hside⟩
      · exact ⟨p,hp,q,hq,hx,hy,h₂ ▸ hs,h₁ ▸ hr,hside⟩
    unfold sgn at hpq
    rcases mul_pos_iff.mp hpq with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact h' p q hp hq (by omega) (by omega)
    · exact h' q p hq hp (by omega) (by omega)
  · right
    intro p hp q hq
    by_contra! h
    exact hr ⟨p,hp,q,hq,h⟩

/-- Comparability of points follows when the product of coordinate
differences is always nonnegative, including equal coordinates. -/
theorem coord_comparable {a b c d : ℤ} (h : 0≤(c-a)*(d-b)) :
    (a≤c ∧ b≤d) ∨ (c≤a ∧ d≤b) := by
  rcases le_total a c with hx|hx <;> rcases le_total b d with hy|hy
  · exact Or.inl ⟨hx,hy⟩
  · rcases lt_or_eq_of_le hx with h1|h1
    · rcases lt_or_eq_of_le hy with h2|h2
      · have hneg := mul_neg_of_pos_of_neg (show 0<c-a by omega) (show d-b<0 by omega)
        omega
      · left; omega
    · right; omega
  · rcases lt_or_eq_of_le hx with h1|h1
    · rcases lt_or_eq_of_le hy with h2|h2
      · have hneg := mul_neg_of_neg_of_pos (show c-a<0 by omega) (show 0<d-b by omega)
        omega
      · right; omega
    · left; omega
  · exact Or.inr ⟨hx,hy⟩

/-- The cut theorem applies to both monotone sectors by taking t=±1. -/
theorem width_of_one_sign {n : ℕ} (hn : 1≤n) (S : Finset Pt)
    (hspan : ∀ p∈S, ∀ q∈S, |q.1-p.1|≤(n:ℤ) ∧ |q.2-p.2|≤(n:ℤ))
    (hno : NoBad S) (t : ℤ) (ht : t=1 ∨ t= -1)
    (hsign : ∀ p∈S, ∀ q∈S, 0≤t*sgn p q) :
    WidthGood n S := by
  classical
  let I := {p : Pt // p∈S}
  let x (i : I) : ℤ := i.1.1
  let y (i : I) : ℤ := t*i.1.2
  let key (i : I) := x i+y i
  have hcomp (i j : I) : (x i≤x j ∧ y i≤y j) ∨ (x j≤x i ∧ y j≤y i) := by
    apply coord_comparable
    have h := hsign i.1 i.2 j.1 j.2
    unfold sgn at h
    dsimp [x,y]
    nlinarith only [h]
  have hinj : Function.Injective key := by
    intro i j h
    have h' : x i+y i=x j+y j := h
    have hc := hcomp i j
    have hx : x i=x j := by omega
    have hy : y i=y j := by omega
    apply Subtype.ext
    apply Prod.ext
    · exact hx
    · dsimp [y] at hy
      rcases ht with rfl|rfl <;> omega
  let ord : LinearOrder I := LinearOrder.lift' key hinj
  have hmono (i j : I) (hij : key i<key j) :
      0≤x j-x i ∧ 0≤y j-y i ∧ 0<(x j-x i)+(y j-y i) := by
    dsimp [key] at hij
    have hc := hcomp i j
    omega
  have hdist (i j : I) : |x j-x i|≤(n:ℤ) ∧ |y j-y i|≤(n:ℤ) := by
    have H := hspan i.1 i.2 j.1 j.2
    dsimp [x,y]
    rcases ht with rfl|rfl
    · simpa using H
    · rw [show (-1:ℤ)*j.1.2-(-1)*i.1.2=-(j.1.2-i.1.2) by ring,abs_neg]
      exact H
  have hbound (i j : I) (hij : key i<key j) : (x j-x i)+(y j-y i)≤2*(n:ℤ) := by
    obtain ⟨h1,h2,h3⟩ := hmono i j hij
    have hd := hdist i j
    rw [abs_of_nonneg h1,abs_of_nonneg h2] at hd
    omega
  rcases @ChessboardHelper.finite_monotone_cuts I (inferInstance) ord n hn x y
      (fun i j h => hmono i j h) (fun i j h => hbound i j h) with
    ⟨A,B,hA,hB,hN,hW⟩ | ⟨i,j,k,hij,hjk,hD⟩
  · refine ⟨A,t*B,?_,?_,?_⟩
    · rcases ht with rfl|rfl <;> simp [abs_of_pos hA,abs_of_neg hB] <;> omega
    · rcases ht with rfl|rfl <;> simp [abs_of_pos hA,abs_of_neg hB] <;> omega
    · intro p hp q hq
      have hw := hW ⟨p,hp⟩ ⟨q,hq⟩
      dsimp [x,y] at hw
      have he : A*(p.1-q.1)+(t*B)*(p.2-q.2)=A*(p.1-q.1)+B*(t*p.2-t*q.2) := by ring
      rw [he]
      rcases ht with rfl|rfl <;> simp [abs_of_pos hA,abs_of_neg hB] at * <;> linarith
  · exfalso
    have hij0 : key i<key j := hij
    have hjk0 : key j<key k := hjk
    have hij' := hmono i j hij0
    have hjk' := hmono j k hjk0
    have hik' := hmono i k (lt_trans hij0 hjk0)
    have hd (a b : I) (h : key a<key b) :
        dist a.1 b.1=(x b-x a)+(y b-y a) := by
      obtain ⟨hx,hy,_⟩ := hmono a b h
      unfold dist
      dsimp [x,y] at hx hy ⊢
      rw [abs_of_nonneg hx]
      rcases ht with rfl|rfl
      · simp only [one_mul] at hy ⊢
        rw [abs_of_nonneg hy]
      · have hh : b.1.2-a.1.2≤0 := by omega
        rw [abs_of_nonpos hh]
        ring
    have he :
      (x j-x i)*(y k-y j)-(y j-y i)*(x k-x j) =
        t*det i.1 j.1 k.1 := by
      dsimp [x,y,det]
      ring
    rw [he,abs_mul] at hD
    have ht' : |t|=1 := by rcases ht with rfl|rfl <;> norm_num
    rw [ht',one_mul] at hD
    apply hno i.1 i.2 j.1 j.2 k.1 k.2
    unfold Bad
    rw [hd i j hij0, hd i k (lt_trans hij0 hjk0), hd j k hjk0]
    omega

theorem width_of_no_obstructions {n : ℕ} (hn : 1≤n) (S : Finset Pt)
    (hspan : ∀ p∈S, ∀ q∈S, |q.1-p.1|≤(n:ℤ) ∧ |q.2-p.2|≤(n:ℤ))
    (hno : NoBad S) (hthin : ¬ ThinRect S) : WidthGood n S := by
  rcases one_sign hno hthin with h|h
  · apply width_of_one_sign hn S hspan hno 1 (Or.inl rfl)
    simpa using h
  · apply width_of_one_sign hn S hspan hno (-1) (Or.inr rfl)
    intro p hp q hq
    have hh := h p hp q hq
    simp
    omega

theorem width_avoids_obstructions {n : ℕ} {S : Finset Pt}
    (h : WidthGood n S) : NoBad S ∧ ¬ ThinRect S := by
  obtain ⟨A,B,hAB,hN,hW⟩ := h
  constructor
  · intro p hp q hq r hr H
    obtain ⟨hpos,hpq,hpr,hqr⟩ := H
    have hd (u v : Pt) : ChessboardInt.dist1 u v=dist u v := by
      unfold ChessboardInt.dist1 dist
      rw [abs_sub_comm u.1 v.1,abs_sub_comm u.2 v.2]
    have hw (u v : Pt) (hu : u∈S) (hv : v∈S) :
        ChessboardInt.proj A B u-ChessboardInt.proj A B v< |A|+|B| := by
      have H := hW u hu v hv
      unfold ChessboardInt.proj
      linarith only [H]
    have hpair : ∀ z∈({p,q,r}:Finset Pt), ∀ w∈({p,q,r}:Finset Pt),
        ChessboardInt.proj A B z-ChessboardInt.proj A B w< |A|+|B| := by
      intro z hz w hw'
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz hw'
      rcases hz with hz|hz|hz <;> rcases hw' with hz'|hz'|hz' <;>
        subst z <;> subst w <;> exact hw _ _ (by assumption) (by assumption)
    have h₁ : ChessboardInt.dist1 p q≤ |det p q r| := by rwa [hd]
    have h₂ : ChessboardInt.dist1 p r≤ |det p q r| := by rwa [hd]
    have h₃ : ChessboardInt.dist1 q r≤ |det p q r| := by rwa [hd]
    have hh := ChessboardInt.arbitrary_projection_det hAB hpos hpair h₁ h₂ h₃
    change |det p q r|< |det p q r| at hh
    exact (lt_irrefl _) hh
  · intro hthin
    obtain ⟨p,hp,q,hq,hpx,hpy,hr,hs,_⟩ := hthin
    have habs (u v : Pt) (hu : u∈S) (hv : v∈S) :
        |A*(v.1-u.1)+B*(v.2-u.2)|< |A|+|B| := by
      rw [abs_lt]
      have H := hW u hu v hv
      have H' := hW v hv u hu
      constructor <;> linarith
    have h1 := habs p q hp hq
    have h2 := habs (p.1,q.2) (q.1,p.2) hr hs
    change |A*(q.1-p.1)+B*(p.2-q.2)|< |A|+|B| at h2
    have he : A*(q.1-p.1)-B*(q.2-p.2)=A*(q.1-p.1)+B*(p.2-q.2) := by ring
    exact ChessboardInt.opposed_pairs_forbid_width
      (dx:=q.1-p.1) (dy:=q.2-p.2) (ux:=q.1-p.1) (uy:=q.2-p.2) hAB
      (by omega) (by omega) (by omega) (by omega) h1 (by rwa [he])

/-- Exact bounded-integer-width criterion: only determinant triples and
thin axis-aligned rectangles are required. Applies to any translated box
of coordinate spans at most n. -/
theorem width_iff_no_obstructions {n : ℕ} (hn : 1≤n) (S : Finset Pt)
    (hspan : ∀ p∈S, ∀ q∈S, |q.1-p.1|≤(n:ℤ) ∧ |q.2-p.2|≤(n:ℤ)) :
    WidthGood n S ↔ NoBad S ∧ ¬ ThinRect S := by
  constructor
  · exact width_avoids_obstructions
  · rintro ⟨hno,hthin⟩
    exact width_of_no_obstructions hn S hspan hno hthin

/-- Helly-four consequence in the actual bounded integer formulation. -/
theorem width_helly_four {n : ℕ} (hn : 1≤n) (S : Finset Pt)
    (hspan : ∀ p∈S, ∀ q∈S, |q.1-p.1|≤(n:ℤ) ∧ |q.2-p.2|≤(n:ℤ))
    (hall : ∀ T ⊆ S, T.card≤4 → WidthGood n T) : WidthGood n S := by
  classical
  apply width_of_no_obstructions hn S hspan
  · intro p hp q hq r hr H
    let T : Finset Pt := {p,q,r}
    have hTS : T⊆S := by
      intro u hu
      simp [T] at hu
      rcases hu with rfl|rfl|rfl <;> assumption
    have hcard : T.card≤4 := by
      have h1 := Finset.card_insert_le p ({q,r}:Finset Pt)
      have h2 := Finset.card_insert_le q ({r}:Finset Pt)
      simp only [Finset.card_singleton] at h2
      change ({p,q,r}:Finset Pt).card≤4
      omega
    exact (width_avoids_obstructions (hall T hTS hcard)).1
      p (by simp [T]) q (by simp [T]) r (by simp [T]) H
  · intro hh
    obtain ⟨p,hp,q,hq,hpx,hpy,hr,hs,hside⟩ := hh
    let T : Finset Pt := {p,q,(p.1,q.2),(q.1,p.2)}
    have hTS : T⊆S := by
      intro u hu
      simp [T] at hu
      rcases hu with rfl|rfl|rfl|rfl <;> assumption
    have hcard : T.card≤4 := by
      have h1 := Finset.card_insert_le p ({q,(p.1,q.2),(q.1,p.2)}:Finset Pt)
      have h2 := Finset.card_insert_le q ({(p.1,q.2),(q.1,p.2)}:Finset Pt)
      have h3 := Finset.card_insert_le (p.1,q.2) ({(q.1,p.2)}:Finset Pt)
      simp only [Finset.card_singleton] at h3
      change ({p,q,(p.1,q.2),(q.1,p.2)}:Finset Pt).card≤4
      omega
    exact (width_avoids_obstructions (hall T hTS hcard)).2
      ⟨p,by simp [T],q,by simp [T],hpx,hpy,by simp [T],by simp [T],hside⟩

end ChessboardGrid
#print axioms ChessboardGrid.width_of_no_obstructions

#print axioms ChessboardGrid.width_iff_no_obstructions

#print axioms ChessboardGrid.width_helly_four
