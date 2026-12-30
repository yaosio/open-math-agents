-- Positive-normal strip feasibility is order-convex along a coordinatewise
-- monotone chain, in every finite dimension. Independent of chessboard size.
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ByContra

open scoped BigOperators
namespace AnchorInterval

theorem mix_into_open_interval {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {w a b : F} (hw : 0<w) (ha : -w<a) (hb : b<w) :
    ∃ t:F, 0≤t ∧ t≤1 ∧ -w<t*a+(1-t)*b ∧ t*a+(1-t)*b<w := by
  by_cases h1 : a<w
  · exact ⟨1,by linarith,le_rfl,by simpa using ha,by simpa using h1⟩
  by_cases h2 : -w<b
  · exact ⟨0,le_rfl,by linarith,by simpa using h2,by simpa using hb⟩
  have hp : 0<a-b := by linarith [le_of_not_gt h1,le_of_not_gt h2]
  let t := -b/(a-b)
  have ht0 : 0≤t := div_nonneg (by linarith [le_of_not_gt h2]) hp.le
  have ht1 : t≤1 := by
    dsimp [t]
    apply (div_le_iff₀ hp).2
    linarith [le_of_not_gt h1]
  have he : t*a+(1-t)*b=0 := by
    dsimp [t]
    field_simp [ne_of_gt hp]
    <;> ring
  exact ⟨t,ht0,ht1,by rw [he]; linarith,by rwa [he]⟩

variable {ι F : Type*} [Fintype ι] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def score (a : ι→F) (c : F) (p : ι→F) : F :=
  (∑ i, a i*p i)-c

def Fits (w : F) (S : Set (ι→F)) : Prop :=
  ∃ (a : ι→F) (c : F), (∀ i, 0≤a i) ∧ (∑ i,a i)=1 ∧
    ∀ p∈S, -w<score a c p ∧ score a c p<w

theorem score_mono {a : ι→F} {c:F} (ha : ∀ i,0≤a i) {p q : ι→F}
    (h : ∀ i,p i≤q i) : score a c p≤score a c q := by
  unfold score
  apply sub_le_sub_right
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (h i) (ha i)

theorem score_mix (t:F) (a b : ι→F) (c d : F) (p : ι→F) :
    score (fun i=>t*a i+(1-t)*b i) (t*c+(1-t)*d) p =
      t*score a c p+(1-t)*score b d p := by
  unfold score
  have he : ∑ i, (t*a i+(1-t)*b i)*p i =
      ∑ i, (t*(a i*p i)+(1-t)*(b i*p i)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  ring

/-- Fixed feasible material plus an anchor: feasible anchor positions
are order-convex along the coordinatewise preorder. The normal is
nonnegative and has L1 norm one; in dimension two this is the
descending-line sector. -/
theorem strip_anchor_order_convex {w:F} (hw:0<w)
    (S : Set (ι→F)) {p q r:ι→F}
    (hpq:∀ i,p i≤q i) (hqr:∀ i,q i≤r i)
    (hp:Fits w (insert p S)) (hr:Fits w (insert r S)) :
    Fits w (insert q S) := by
  obtain ⟨a,c,ha,ha1,hA⟩ := hp
  obtain ⟨b,d,hb,hb1,hB⟩ := hr
  have hqL : -w<score a c q :=
    lt_of_lt_of_le (hA p (Set.mem_insert _ _)).1 (score_mono ha hpq)
  have hqU : score b d q<w :=
    lt_of_le_of_lt (score_mono hb hqr) (hB r (Set.mem_insert _ _)).2
  obtain ⟨t,ht0,ht1,hqL',hqU'⟩ := mix_into_open_interval hw hqL hqU
  have ht' : 0≤1-t := sub_nonneg.mpr ht1
  refine ⟨fun i=>t*a i+(1-t)*b i,t*c+(1-t)*d,?_,?_,?_⟩
  · intro i
    exact add_nonneg (mul_nonneg ht0 (ha i)) (mul_nonneg ht' (hb i))
  · rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,ha1,hb1]
    ring
  · intro x hx
    rw [score_mix]
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact ⟨hqL',hqU'⟩
    · obtain ⟨haL,haU⟩ := hA x (Set.mem_insert_of_mem _ hx)
      obtain ⟨hbL,hbU⟩ := hB x (Set.mem_insert_of_mem _ hx)
      have h1 := mul_le_mul_of_nonneg_left haL.le ht0
      have h2 := mul_le_mul_of_nonneg_left hbL.le ht'
      have h3 := mul_le_mul_of_nonneg_left haU.le ht0
      have h4 := mul_le_mul_of_nonneg_left hbU.le ht'
      rcases eq_or_lt_of_le ht0 with hzero|hpos
      · have he : t=0 := hzero.symm
        simp [he,hbL,hbU]
      · have h5 := mul_lt_mul_of_pos_left haL hpos
        have h6 := mul_lt_mul_of_pos_left haU hpos
        constructor <;> nlinarith

end AnchorInterval
#print axioms AnchorInterval.strip_anchor_order_convex
