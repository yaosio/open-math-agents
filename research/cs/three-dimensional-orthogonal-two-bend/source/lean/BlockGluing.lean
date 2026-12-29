import OMAStatements.S_e_topp46_3d_orth_2bend
import Mathlib.Tactic

namespace OrthBlock
open OMA.S_e_topp46_3d_orth_2bend
open Set

variable {n m : ℕ} (G : SimpleGraph (Fin n)) (blk : Fin n → Fin m)

/-- The graph of edges internal to a block. -/
def inside : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ blk u = blk v
  symm := by
    constructor
    intro a b h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro a h
    exact G.loopless.irrefl a h.1

def outEdge (u v : Fin n) : Prop := u < v ∧ G.Adj u v ∧ blk u ≠ blk v

def onHeight (p : Point) (h : Int) : Point :=
  fun i => if i = 2 then h else p i

def vert (p : Point) (h : Int) : Set Point := segment p (onHeight p h)

def horiz (p q : Point) (h : Int) : Set Point :=
  segment (onHeight p h) (onHeight q h)

def connector (p q : Point) (h : Int) : Set Point :=
  vert p h ∪ horiz p q h ∪ vert q h

lemma onHeight_zero (p : Point) (h : Int) : onHeight p h 0 = p 0 := by
  simp [onHeight]
lemma onHeight_one (p : Point) (h : Int) : onHeight p h 1 = p 1 := by
  simp [onHeight]
lemma onHeight_two (p : Point) (h : Int) : onHeight p h 2 = h := by
  simp [onHeight]

lemma vert_fixed (p z : Point) (h : Int) (hz : z ∈ vert p h) :
    z 0 = p 0 ∧ z 1 = p 1 := by
  have h0 := hz 0
  have h1 := hz 1
  simp [onHeight] at h0 h1
  exact ⟨le_antisymm h0.2 h0.1, le_antisymm h1.2 h1.1⟩

lemma horiz_fixed (p q z : Point) (h : Int) (hx : p 0 = q 0)
    (hz : z ∈ horiz p q h) : z 0 = p 0 ∧ z 2 = h := by
  have h0 := hz 0
  have h2 := hz 2
  simp [onHeight, ← hx] at h0 h2
  exact ⟨le_antisymm h0.2 h0.1, le_antisymm h2.2 h2.1⟩

lemma connector_fixed (p q z : Point) (h : Int) (hx : p 0 = q 0)
    (hz : z ∈ connector p q h) : z 0 = p 0 := by
  rcases hz with (hz | hz) | hz
  · exact (vert_fixed p z h hz).1
  · exact (horiz_fixed p q z h hx hz).1
  · exact (vert_fixed q z h hz).1.trans hx.symm

lemma connector_route (p q : Point) (h : Int)
    (hx : p 0 = q 0) (hy : p 1 ≠ q 1)
    (hp : p 2 ≠ h) (hq : q 2 ≠ h) : Route p q (connector p q h) := by
  refine Or.inr (Or.inr ⟨onHeight p h, onHeight q h, 2, 1, 2, ?_, ?_, ?_, by decide, by decide, ?_, ?_⟩)
  · refine ⟨by simpa [onHeight] using hp, ?_⟩
    intro i hi
    simp [onHeight, hi]
  · refine ⟨by simpa [onHeight] using hy, ?_⟩
    intro i hi
    fin_cases i
    · simpa [onHeight] using hx
    · contradiction
    · simp [onHeight]
  · refine ⟨by simpa [onHeight] using hq.symm, ?_⟩
    intro i hi
    simp [onHeight, hi]
  · rw [Set.disjoint_left]
    intro z h1 h2
    have a := (vert_fixed p z h h1).2
    have hb : z ∈ vert q h := by
      intro i
      have t := h2 i
      simpa only [vert, OMA.S_e_topp46_3d_orth_2bend.segment, min_comm, max_comm] using t
    exact hy (a.symm.trans (vert_fixed q z h hb).2)
  · unfold connector vert horiz
    congr 1
    ext z
    simp [OMA.S_e_topp46_3d_orth_2bend.segment, min_comm, max_comm]

variable (pos : Fin n → Point) (internal : Fin n → Fin n → Set Point)
variable (Ylo Yhi Zlo Zhi : Fin m → Int)
def inY (b : Fin m) (y : Int) : Prop := Ylo b ≤ y ∧ y ≤ Yhi b
def inZ (b : Fin m) (z : Int) : Prop := Zlo b ≤ z ∧ z ≤ Zhi b

/-- Lift internal block drawings by two-bend connectors. The hypotheses are
exactly the clearance and ordering conditions in the ordinary construction.
No facts about clique structure or factorization are presumed here. -/
theorem glue (h : Fin n → Fin n → Int)
    (hin : Drawing (inside G blk) pos internal)
    (hVY : ∀ v, inY Ylo Yhi (blk v) (pos v 1))
    (hVZ : ∀ v, inZ Zlo Zhi (blk v) (pos v 2))
    (hY : ∀ b c, b ≠ c → ∀ y, inY Ylo Yhi b y → inY Ylo Yhi c y → False)
    (hIY : ∀ u v, u < v → G.Adj u v → blk u = blk v → ∀ p,
      p ∈ internal u v → inY Ylo Yhi (blk u) (p 1))
    (hIZ : ∀ u v, u < v → G.Adj u v → blk u = blk v → ∀ p,
      p ∈ internal u v → inZ Zlo Zhi (blk u) (p 2))
    (hX : ∀ u v, outEdge G blk u v → pos u 0 = pos v 0)
    (hH : ∀ u v, outEdge G blk u v → ∀ b, ¬ inZ Zlo Zhi b (h u v))
    (hUnique : ∀ u v s t, outEdge G blk u v → outEdge G blk s t →
      (u,v) ≠ (s,t) → pos u 0 ≠ pos s 0)
    (hRayV : ∀ u v, outEdge G blk u v → ∀ w, (w = u ∨ w = v) →
      ∀ a, blk a = blk w → pos a ∈ vert (pos w) (h u v) → a = w)
    (hRayI : ∀ u v, outEdge G blk u v → ∀ w, (w = u ∨ w = v) →
      ∀ s t, s < t → G.Adj s t → blk s = blk t → blk s = blk w →
      ∀ p, p ∈ vert (pos w) (h u v) → p ∈ internal s t → p = pos w) :
    ∃ r, Drawing G pos r := by
  classical
  let r := fun u v => if blk u = blk v then internal u v else connector (pos u) (pos v) (h u v)
  have extRoute : ∀ u v, outEdge G blk u v → Route (pos u) (pos v) (connector (pos u) (pos v) (h u v)) := by
    intro u v he
    have hy : pos u 1 ≠ pos v 1 := by
      intro eq
      exact hY _ _ he.2.2 _ (hVY u) (eq.symm ▸ hVY v)
    have hu : pos u 2 ≠ h u v := fun eq => hH u v he (blk u) (eq ▸ hVZ u)
    have hv : pos v 2 ≠ h u v := fun eq => hH u v he (blk v) (eq ▸ hVZ v)
    exact connector_route _ _ _ (hX u v he) hy hu hv
  have extVertex : ∀ u v, outEdge G blk u v → ∀ a,
      pos a ∈ connector (pos u) (pos v) (h u v) → a = u ∨ a = v := by
    intro u v he a ha
    rcases ha with (ha | ha) | ha
    · have eq := (vert_fixed _ _ _ ha).2
      have b : blk a = blk u := by
        by_contra ne
        exact hY _ _ ne _ (hVY a) (eq.symm ▸ hVY u)
      exact Or.inl (hRayV _ _ he u (.inl rfl) a b ha)
    · have eq := (horiz_fixed _ _ _ _ (hX u v he) ha).2
      exact False.elim (hH _ _ he (blk a) (eq ▸ hVZ a))
    · have eq := (vert_fixed _ _ _ ha).2
      have b : blk a = blk v := by
        by_contra ne
        exact hY _ _ ne _ (hVY a) (eq.symm ▸ hVY v)
      exact Or.inr (hRayV _ _ he v (.inr rfl) a b ha)
  have extInt : ∀ u v, outEdge G blk u v → ∀ s t, s < t → G.Adj s t →
      blk s = blk t → ∀ p, p ∈ connector (pos u) (pos v) (h u v) →
      p ∈ internal s t → ∃ w, (w = u ∨ w = v) ∧ (w = s ∨ w = t) ∧ p = pos w := by
    intro u v he s t st e ht p ha hb
    have one (w : Fin n) (hw : w = u ∨ w = v)
        (hz : p ∈ vert (pos w) (h u v)) :
        ∃ w, (w = u ∨ w = v) ∧ (w = s ∨ w = t) ∧ p = pos w := by
      have eq := (vert_fixed _ _ _ hz).2
      have bs : blk s = blk w := by
        by_contra ne
        exact hY _ _ ne _ (hIY s t st e ht p hb) (eq.symm ▸ hVY w)
      have eqp := hRayI u v he w hw s t st e ht bs p hz hb
      have inc := (hin.2 s t st ⟨e, ht⟩).2.1 w (eqp ▸ hb)
      exact ⟨w, hw, inc, eqp⟩
    rcases ha with (ha | ha) | ha
    · exact one u (.inl rfl) ha
    · have eq := (horiz_fixed _ _ _ _ (hX u v he) ha).2
      exact False.elim (hH _ _ he (blk s) (eq ▸ hIZ s t st e ht p hb))
    · exact one v (.inr rfl) ha
  refine ⟨r, hin.1, ?_⟩
  intro u v uv e
  by_cases h1 : blk u = blk v
  · have one := hin.2 u v uv ⟨e, h1⟩
    refine ⟨by simpa [r, h1] using one.1, ?_, ?_⟩
    · intro w hw
      exact one.2.1 w (by simpa [r,h1] using hw)
    · intro s t st f neq p a b
      have a' : p ∈ internal u v := by simpa [r,h1] using a
      by_cases h2 : blk s = blk t
      · exact one.2.2 s t st ⟨f,h2⟩ neq p a' (by simpa [r,h2] using b)
      · obtain ⟨w,hwa,hwb,eq⟩ := extInt s t ⟨st,f,h2⟩ u v uv e h1 p (by simpa [r,h2] using b) a'
        exact ⟨w,hwb,hwa,eq⟩
  · have he : outEdge G blk u v := ⟨uv,e,h1⟩
    refine ⟨by simpa [r,h1] using extRoute u v he, ?_, ?_⟩
    · intro w hw
      exact extVertex u v he w (by simpa [r,h1] using hw)
    · intro s t st f neq p a b
      have a' : p ∈ connector (pos u) (pos v) (h u v) := by simpa [r,h1] using a
      by_cases h2 : blk s = blk t
      · exact extInt u v he s t st f h2 p a' (by simpa [r,h2] using b)
      · have hs : outEdge G blk s t := ⟨st,f,h2⟩
        have b' : p ∈ connector (pos s) (pos t) (h s t) := by simpa [r,h2] using b
        exact False.elim (hUnique u v s t he hs neq
          ((connector_fixed _ _ _ _ (hX u v he) a').symm.trans
            (connector_fixed _ _ _ _ (hX s t hs) b')))

#print axioms glue
end OrthBlock
