import OMAStatements.S_e_topp46_3d_orth_2bend
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

import Stretch
namespace K7Negative
open OMA.S_e_topp46_3d_orth_2bend

def missing : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ¬ ((u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))
  symm := by
    constructor
    intro a b h
    exact ⟨h.1.symm, fun q => h.2 (q.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩))⟩
  loopless := by
    constructor
    intro a h
    exact h.1 rfl

set_option synthInstance.maxSize 12000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem two_terminal_rays : ∃ (p : Fin 7 → Point) (c d : Fin 7 → Fin 7 → Point),
    (∀ u i, -15 ≤ p u i ∧ p u i ≤ 15) ∧
    (∀ u v i, -15 ≤ c u v i ∧ c u v i ≤ 15 ∧ -15 ≤ d u v i ∧ d u v i ≤ 15) ∧
    Drawing missing p (fun u v => OrthStretch.triple (p u) (c u v) (d u v) (p v)) ∧
    (∀ u v, u < v → missing.Adj u v → ∃ i j k, Along (p u) (c u v) i ∧ Along (c u v) (d u v) j ∧ Along (d u v) (p v) k ∧ i ≠ j ∧ j ≠ k ∧ Disjoint (segment (p u) (c u v)) (segment (d u v) (p v))) ∧ p 3 0 < p 4 0 ∧
    ∀ v : Fin 7, v = 3 ∨ v = 4 → ∀ z : Point,
      z 0 = p v 0 → z 1 = p v 1 → z 2 ≤ p v 2 →
      ∀ u w : Fin 7, u < w → missing.Adj u w → z ∈ OrthStretch.triple (p u) (c u w) (d u w) (p w) → z = p v := by
  let p : Fin 7 → Point := ![![2, 2, -2], ![3, 1, -3], ![3, 3, -1], ![1, 3, -3], ![4, 3, -5], ![5, 4, -3], ![3, 5, -4]]
  let c : Fin 7 → Fin 7 → Point := ![
    ![![0, 0, 0], ![2, 1, -2], ![2, 2, -1], ![1, 2, -2], ![4, 2, -2], ![2, 4, -2], ![2, 2, -4]],
    ![![0, 0, 0], ![0, 0, 0], ![3, 0, -3], ![0, 1, -3], ![3, 1, -5], ![6, 1, -3], ![3, 2, -3]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![3, 3, 0], ![3, 3, -2], ![5, 3, -1], ![3, 6, -1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 3, -6], ![2, 3, -3], ![1, 5, -3]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![5, 3, -5], ![4, 5, -5]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![5, 5, -3]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]
  let d : Fin 7 → Fin 7 → Point := ![
    ![![0, 0, 0], ![3, 1, -2], ![2, 3, -1], ![1, 2, -3], ![4, 2, -5], ![5, 4, -2], ![2, 5, -4]],
    ![![0, 0, 0], ![0, 0, 0], ![3, 0, -1], ![0, 3, -3], ![3, 3, -5], ![6, 4, -3], ![3, 2, -4]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 3, 0], ![4, 3, -2], ![5, 3, -3], ![3, 6, -4]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![4, 3, -6], ![2, 4, -3], ![3, 5, -3]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![5, 4, -5], ![3, 5, -5]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![5, 5, -4]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]
  let ax : Fin 7 → Fin 7 → Fin 3 → Fin 3 := ![
    ![![1, 1, 1], ![1, 0, 2], ![2, 1, 0], ![0, 2, 1], ![0, 2, 1], ![1, 0, 2], ![2, 1, 0]],
    ![![1, 1, 1], ![1, 1, 1], ![1, 2, 1], ![0, 1, 0], ![2, 1, 0], ![0, 1, 0], ![1, 2, 1]],
    ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![2, 0, 2], ![2, 0, 2], ![0, 2, 1], ![1, 2, 1]],
    ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![2, 0, 2], ![0, 1, 0], ![1, 0, 2]],
    ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![0, 1, 2], ![1, 0, 2]],
    ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 2, 0]],
    ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1]]]
  let A (u v : Fin 7) : Fin 3 → Point := ![p u, c u v, d u v]
  let B (u v : Fin 7) : Fin 3 → Point := ![c u v, d u v, p v]
  let L (u v : Fin 7) (s i : Fin 3) := min (A u v s i) (B u v s i)
  let U (u v : Fin 7) (s i : Fin 3) := max (A u v s i) (B u v s i)
  let apart (u v : Fin 7) (s : Fin 3) (x y : Fin 7) (t : Fin 3) :=
    ∃ i : Fin 3, U u v s i < L x y t i ∨ U x y t i < L u v s i
  let meet (u v : Fin 7) (s : Fin 3) (x y : Fin 7) (t : Fin 3) (w : Fin 7) :=
    ∀ i : Fin 3, max (L u v s i) (L x y t i) = p w i ∧ min (U u v s i) (U x y t i) = p w i
  have pinj : ∀ u v, (∀ i, p u i = p v i) → u = v := by decide +kernel
  have valid : ∀ u v, u < v →
      (∀ s, A u v s (ax u v s) ≠ B u v s (ax u v s) ∧
        ∀ i, i ≠ ax u v s → A u v s i = B u v s i) ∧
      ax u v 0 ≠ ax u v 1 ∧ ax u v 1 ≠ ax u v 2 ∧ apart u v 0 u v 2 := by decide +kernel
  have vert : ∀ u v, u < v → ∀ w s,
      (∀ i, L u v s i ≤ p w i ∧ p w i ≤ U u v s i) → w = u ∨ w = v := by decide +kernel
  have cross : ∀ u v, u < v → ∀ x y, x < y → (u = x → v ≠ y) → ∀ s t,
      apart u v s x y t ∨
      ((u = x ∨ u = y) ∧ meet u v s x y t u) ∨
      ((v = x ∨ v = y) ∧ meet u v s x y t v) := by decide +kernel
  let link (u v : Fin 7) (s : Fin 3) := segment (A u v s) (B u v s)
  let r (u v : Fin 7) := link u v 0 ∪ link u v 1 ∪ link u v 2
  have covered {u v} {z : Point} (hz : z ∈ r u v) : ∃ s, z ∈ link u v s := by
    rcases hz with (h|h)|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  have sep {u v s x y t} {z : Point} (h : apart u v s x y t)
      (hz : z ∈ link u v s) (hz' : z ∈ link x y t) : False := by
    obtain ⟨i, h|h⟩ := h
    · exact (not_lt_of_ge ((hz' i).1.trans (hz i).2)) h
    · exact (not_lt_of_ge ((hz i).1.trans (hz' i).2)) h
  have unique {u v s x y t w} {z : Point} (h : meet u v s x y t w)
      (hz : z ∈ link u v s) (hz' : z ∈ link x y t) : z = p w := by
    funext i
    exact le_antisymm ((le_min (hz i).2 (hz' i).2).trans (h i).2.le)
      ((h i).1.ge.trans (max_le (hz i).1 (hz' i).1))
  have rays : ∀ v u w : Fin 7, v = 3 ∨ v = 4 → u < w → ¬(u = 3 ∧ w = 4) → ∀ s : Fin 3,
      U u w s 0 < p v 0 ∨ p v 0 < L u w s 0 ∨
      U u w s 1 < p v 1 ∨ p v 1 < L u w s 1 ∨ p v 2 ≤ L u w s 2 := by decide +kernel
  have order : p 3 0 < p 4 0 := by decide +kernel
  have drawing : Drawing missing p r := by
    refine ⟨fun u v h => pinj u v (congrFun h), ?_⟩
    intro u v uv _
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨h,n₁,n₂,dis⟩ := valid u v uv
      exact Or.inr (Or.inr ⟨c u v, d u v, ax u v 0, ax u v 1, ax u v 2, h 0, h 1,
        h 2, n₁, n₂, Set.disjoint_left.mpr (fun _ => sep dis), rfl⟩)
    · intro w hw
      obtain ⟨s,hs⟩ := covered hw
      exact vert u v uv w s hs
    · intro x y xy _ ne z hz hz'
      obtain ⟨s,hs⟩ := covered hz
      obtain ⟨t,ht⟩ := covered hz'
      rcases cross u v uv x y xy (fun h e => ne (Prod.ext h e)) s t with ha|⟨e,h⟩|⟨e,h⟩
      · exact (sep ha hs ht).elim
      · exact ⟨u,.inl rfl,e,unique h hs ht⟩
      · exact ⟨v,.inr rfl,e,unique h hs ht⟩
  have axes : ∀ u v, u < v → missing.Adj u v → ∃ i j k,
      Along (p u) (c u v) i ∧ Along (c u v) (d u v) j ∧ Along (d u v) (p v) k ∧
      i ≠ j ∧ j ≠ k ∧ Disjoint (segment (p u) (c u v)) (segment (d u v) (p v)) := by
    intro u v uv _
    obtain ⟨h,n₁,n₂,dis⟩ := valid u v uv
    exact ⟨ax u v 0,ax u v 1,ax u v 2,h 0,h 1,h 2,n₁,n₂,Set.disjoint_left.mpr (fun _ => sep dis)⟩
  have pb : ∀ u i, -15 ≤ p u i ∧ p u i ≤ 15 := by decide +kernel
  have cb : ∀ u v i, -15 ≤ c u v i ∧ c u v i ≤ 15 ∧ -15 ≤ d u v i ∧ d u v i ≤ 15 := by decide +kernel
  refine ⟨p,c,d,pb,cb,drawing,axes,order,?_⟩
  intro v hv z hx hy hz u w uw adj h
  obtain ⟨s, hs⟩ := covered h
  rcases rays v u w hv uw (fun hh => adj.2 (Or.inl hh)) s with ha|ha|ha|ha|ha
  · exact False.elim (not_lt_of_ge ((hx.symm ▸ (hs 0).2)) ha)
  · exact False.elim (not_lt_of_ge ((hx.symm ▸ (hs 0).1)) ha)
  · exact False.elim (not_lt_of_ge ((hy.symm ▸ (hs 1).2)) ha)
  · exact False.elim (not_lt_of_ge ((hy.symm ▸ (hs 1).1)) ha)
  · funext i
    fin_cases i
    · exact hx
    · exact hy
    · exact le_antisymm hz (ha.trans (hs 2).1)

#print axioms two_terminal_rays
end K7Negative
