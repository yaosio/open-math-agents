import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace BrandtModerate
open SimpleGraph
open scoped Classical

/-- Move one colliding endpoint to a fresh compatible position. -/
theorem unfold_one_at {W V : Type} [Fintype W] [Fintype V]
    (J : SimpleGraph W) (C : SimpleGraph V) {x y : W} (_e : J.Adj x y)
    (f : W → V) (inj : ∀ a b, a ≠ x → b ≠ x → f a = f b → a = b)
    (blue : ∀ a b, J.Adj a b → f a ≠ f b → Cᶜ.Adj (f a) (f b))
    (p : V) (fp : ∀ w, p ≠ f w) (ok : ∀ w, J.Adj x w → Cᶜ.Adj p (f w)) :
    J.IsContained Cᶜ := by
  classical
  let g (a : W) := if a = x then p else f a
  have one : Function.Injective g := by
    intro a b h
    dsimp [g] at h
    split_ifs at h <;> grind
  refine isContained_iff_exists_le_comap.mpr ⟨⟨g,one⟩, ?_⟩
  intro a b ab
  change Cᶜ.Adj (g a) (g b)
  by_cases ax : a = x
  · subst a; simpa [g,ab.ne.symm] using ok _ ab
  by_cases bx : b = x
  · subst b; simpa [g,ab.ne] using (ok _ ab.symm).symm
  simpa only [g,if_neg ax,if_neg bx] using blue _ _ ab (fun h => ab.ne (inj _ _ ax bx h))

/-- A contracted edge can be unfolded by moving either endpoint or both.
The two fresh distinct positions only need to respect external neighbors.
Triangle-freeness guarantees compatibility if both positions are red
neighbors of the collision vertex. -/
theorem unfold_two_at {W V : Type} [Fintype W] [Fintype V]
    (J : SimpleGraph W) (C : SimpleGraph V) (hc : C.CliqueFree 3)
    {x y : W} (e : J.Adj x y)
    (f : W → V) (same : f x = f y)
    (inj : ∀ a b, a ≠ x → b ≠ x → f a = f b → a = b)
    (blue : ∀ a b, J.Adj a b → f a ≠ f b → Cᶜ.Adj (f a) (f b))
    (p q : V) (pq : p ≠ q) (fp : ∀ w, p ≠ f w) (fq : ∀ w, q ≠ f w)
    (lp : ∀ w, w ≠ y → J.Adj x w → Cᶜ.Adj p (f w))
    (lq : ∀ w, w ≠ x → J.Adj y w → Cᶜ.Adj q (f w)) :
    J.IsContained Cᶜ := by
  classical
  by_cases hp : Cᶜ.Adj p (f y)
  · apply unfold_one_at J C e f inj blue p fp
    intro w hw
    by_cases h : w = y
    · simpa [h] using hp
    · exact lp w h hw
  by_cases hq : Cᶜ.Adj q (f x)
  · have injY : ∀ a b, a ≠ y → b ≠ y → f a = f b → a = b := by
      intro a b ha hb hab
      by_cases ax : a = x
      · subst a
        by_cases bx : b = x
        · exact bx.symm
        have hh : f y = f b := same.symm.trans hab
        exact False.elim (hb (inj y b e.ne.symm bx hh).symm)
      by_cases bx : b = x
      · subst b
        have hh : f a = f y := hab.trans same
        exact False.elim (ha (inj a y ax e.ne.symm hh))
      exact inj a b ax bx hab
    apply unfold_one_at J C e.symm f injY blue q fq
    intro w hw
    by_cases h : w=x
    · simpa [h] using hq
    · exact lq w h hw
  have rp : C.Adj (f x) p := by
    by_contra h
    exact hp ((compl_adj C _ _).mpr ⟨fp y, by
      intro z
      exact h (same ▸ z.symm)⟩)
  have rq : C.Adj (f x) q := by
    by_contra h
    exact hq ((compl_adj C _ _).mpr ⟨fq x, fun z => h z.symm⟩)
  have bpq : Cᶜ.Adj p q := (compl_adj C _ _).mpr ⟨pq,fun e =>
    hc _ (is3Clique_triple_iff.mpr ⟨rp,rq,e⟩)⟩
  let g (a : W) := if a = x then p else if a = y then q else f a
  have one : Function.Injective g := by
    intro a b hab
    dsimp [g] at hab
    split_ifs at hab <;> grind
  refine isContained_iff_exists_le_comap.mpr ⟨⟨g,one⟩, ?_⟩
  intro a b ab
  change Cᶜ.Adj (g a) (g b)
  by_cases ax : a=x
  · subst a
    by_cases by' : b=y
    · subst b; simpa [g,e.ne.symm] using bpq
    · simpa [g,ab.ne.symm,by'] using lp _ by' ab
  by_cases ay : a=y
  · subst a
    by_cases bx : b=x
    · subst b; simpa [g,e.ne.symm] using bpq.symm
    · simpa [g,e.ne.symm,bx,ab.ne.symm] using lq _ bx ab
  by_cases bx : b=x
  · subst b
    simpa [g,ax,ay] using (lp _ ay ab.symm).symm
  by_cases by' : b=y
  · subst b
    simpa [g,ax,ay,e.ne.symm] using (lq _ ax ab.symm).symm
  simpa [g,ax,ay,bx,by'] using blue _ _ ab (fun h => ab.ne (inj _ _ ax bx h))

/-- Degree-count arithmetic if the degree-four vertices form an
independent set and every other vertex has degree at least five. -/
theorem low4_budget {n s l h T : ℕ} (part : s=l+h)
    (h1 : 4*l+5*h ≤ T) (h2 : 8*l ≤ T) (budget : T ≤ 2*n+2*s+2) :
    11*s ≤ 9*(n+1) := by omega

end BrandtModerate

#print axioms BrandtModerate.unfold_two_at
#print axioms BrandtModerate.low4_budget
