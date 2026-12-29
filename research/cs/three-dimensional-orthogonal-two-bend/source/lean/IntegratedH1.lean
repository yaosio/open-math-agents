import OMAStatements.S_e_topp46_3d_orth_2bend
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.VecNotation
import OMAReductions.R_e_topp46_3d_orth_2bend_R1
import OMAReductions.R_e_topp46_3d_orth_2bend_R1_H2_R1

-- Module BlockGluing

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

end OrthBlock

-- Module Stretch

namespace OrthStretch
open OMA.S_e_topp46_3d_orth_2bend
local notation "seg" => OMA.S_e_topp46_3d_orth_2bend.segment
variable (f : Fin 3 → Int → Int) (hf : ∀ i, StrictMono (f i))

def pt (a : Point) : Point := fun i => f i (a i)
def lo (a b : Point) (i : Fin 3) := min (a i) (b i)
def hi (a b : Point) (i : Fin 3) := max (a i) (b i)

include hf
lemma lo_map (a b : Point) (i : Fin 3) : lo (pt f a) (pt f b) i = f i (lo a b i) :=
  ((hf i).monotone.map_min).symm
lemma hi_map (a b : Point) (i : Fin 3) : hi (pt f a) (pt f b) i = f i (hi a b i) :=
  ((hf i).monotone.map_max).symm

lemma pt_injective : Function.Injective (pt f) := by
  intro a b h
  funext i
  exact (hf i).injective (congrFun h i)

lemma along_map {a b : Point} {i : Fin 3} (h : Along a b i) :
    Along (pt f a) (pt f b) i := by
  exact ⟨fun h' => h.1 ((hf i).injective h'), fun j hj => congrArg (f j) (h.2 j hj)⟩

lemma segment_map_iff (a b z : Point) : pt f z ∈ seg (pt f a) (pt f b) ↔ z ∈ seg a b := by
  change (∀ i, lo (pt f a) (pt f b) i ≤ f i (z i) ∧ f i (z i) ≤ hi (pt f a) (pt f b) i) ↔ _
  simp only [lo_map f hf, hi_map f hf, (hf _).le_iff_le]
  rfl

/-- Every intersection of stretched boxes certifies an original intersection.
If that original intersection was a singleton its stretched intersection is
the corresponding singleton as well; no surjectivity of the stretch needed. -/
lemma meet_map {a b c d z : Point} (ha : z ∈ seg (pt f a) (pt f b))
    (hb : z ∈ seg (pt f c) (pt f d)) :
    ∃ x y : Point, x ∈ seg a b ∧ x ∈ seg c d ∧ y ∈ seg a b ∧ y ∈ seg c d ∧
      ∀ i, f i (x i) ≤ z i ∧ z i ≤ f i (y i) := by
  let x : Point := fun i => max (lo a b i) (lo c d i)
  let y : Point := fun i => min (hi a b i) (hi c d i)
  have hlow (i : Fin 3) : f i (x i) ≤ z i := by
    change f i (max (lo a b i) (lo c d i)) ≤ z i
    rw [(hf i).monotone.map_max]
    exact max_le (by rw [← lo_map f hf]; exact (ha i).1)
      (by rw [← lo_map f hf]; exact (hb i).1)
  have hhigh (i : Fin 3) : z i ≤ f i (y i) := by
    change z i ≤ f i (min (hi a b i) (hi c d i))
    rw [(hf i).monotone.map_min]
    exact le_min (by rw [← hi_map f hf]; exact (ha i).2)
      (by rw [← hi_map f hf]; exact (hb i).2)
  have hxy (i : Fin 3) : x i ≤ y i := (hf i).le_iff_le.mp ((hlow i).trans (hhigh i))
  exact ⟨x,y,fun i => ⟨le_max_left _ _, (hxy i).trans (min_le_left _ _)⟩,
    fun i => ⟨le_max_right _ _, (hxy i).trans (min_le_right _ _)⟩,
    fun i => ⟨(le_max_left _ _).trans (hxy i),min_le_left _ _⟩,
    fun i => ⟨(le_max_right _ _).trans (hxy i),min_le_right _ _⟩,
    fun i => ⟨hlow i,hhigh i⟩⟩

lemma disjoint_map {a b c d : Point} (h : Disjoint (seg a b) (seg c d)) :
    Disjoint (seg (pt f a) (pt f b)) (seg (pt f c) (pt f d)) := by
  rw [Set.disjoint_left] at *
  intro z ha hb
  obtain ⟨x,y,xa,xb,_,_,_⟩ := meet_map f hf ha hb
  exact h xa xb

lemma singleton_map {a b c d w z : Point}
    (h : ∀ x, x ∈ seg a b → x ∈ seg c d → x = w)
    (ha : z ∈ seg (pt f a) (pt f b)) (hb : z ∈ seg (pt f c) (pt f d)) :
    z = pt f w := by
  obtain ⟨x,y,xa,xb,ya,yb,bounds⟩ := meet_map f hf ha hb
  rw [h x xa xb,h y ya yb] at bounds
  exact funext (fun i => le_antisymm (bounds i).2 (bounds i).1)

def triple (a c d b : Point) := seg a c ∪ seg c d ∪ seg d b

lemma triple_map_iff (a c d b z : Point) :
    pt f z ∈ triple (pt f a) (pt f c) (pt f d) (pt f b) ↔ z ∈ triple a c d b := by
  simp only [triple, Set.mem_union, segment_map_iff f hf]

lemma triple_intersection_map {a c d b x e g y z : Point} (S : Set Point)
    (h : ∀ q, q ∈ triple a c d b → q ∈ triple x e g y → q ∈ S)
    (hs : ∀ p q, p ∈ S → q ∈ S → p = q)
    (ha : z ∈ triple (pt f a) (pt f c) (pt f d) (pt f b))
    (hb : z ∈ triple (pt f x) (pt f e) (pt f g) (pt f y)) :
    ∃ q, q ∈ S ∧ z = pt f q := by
  have pair {a' b' x' y' : Point}
      (h1 : seg a' b' ⊆ triple a c d b) (h2 : seg x' y' ⊆ triple x e g y)
      (ha : z ∈ seg (pt f a') (pt f b')) (hb : z ∈ seg (pt f x') (pt f y')) :
      ∃ q, q ∈ S ∧ z = pt f q := by
    obtain ⟨p,q,pa,pb,qa,qb,hpq⟩ := meet_map f hf ha hb
    have ps := h p (h1 pa) (h2 pb)
    have qs := h q (h1 qa) (h2 qb)
    rw [← hs p q ps qs] at hpq
    exact ⟨p,ps,funext fun i => le_antisymm (hpq i).2 (hpq i).1⟩
  rcases ha with (ha|ha)|ha <;> rcases hb with (hb|hb)|hb
  all_goals
    first
    | exact pair (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inl h)) ha hb
    | exact pair (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inr h)) ha hb
    | exact pair (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inr h) ha hb
    | exact pair (fun _ h => Or.inl (Or.inr h)) (fun _ h => Or.inl (Or.inl h)) ha hb
    | exact pair (fun _ h => Or.inl (Or.inr h)) (fun _ h => Or.inl (Or.inr h)) ha hb
    | exact pair (fun _ h => Or.inl (Or.inr h)) (fun _ h => Or.inr h) ha hb
    | exact pair (fun _ h => Or.inr h) (fun _ h => Or.inl (Or.inl h)) ha hb
    | exact pair (fun _ h => Or.inr h) (fun _ h => Or.inl (Or.inr h)) ha hb
    | exact pair (fun _ h => Or.inr h) (fun _ h => Or.inr h) ha hb

/-- Coordinate stretching preserves a three-link drawing exactly. -/
theorem drawing_map {n : Nat} {G : SimpleGraph (Fin n)}
    (p : Fin n → Point) (c d : Fin n → Fin n → Point)
    (h : Drawing G p (fun u v => triple (p u) (c u v) (d u v) (p v)))
    (ha : ∀ u v, u < v → G.Adj u v → ∃ i j k,
      Along (p u) (c u v) i ∧ Along (c u v) (d u v) j ∧ Along (d u v) (p v) k ∧
      i ≠ j ∧ j ≠ k ∧ Disjoint (seg (p u) (c u v)) (seg (d u v) (p v))) :
    Drawing G (pt f ∘ p) (fun u v => triple (pt f (p u)) (pt f (c u v)) (pt f (d u v)) (pt f (p v))) := by
  refine ⟨(pt_injective f hf).comp h.1, ?_⟩
  intro u v uv e
  obtain ⟨i,j,k,hi,hj,hk,ij,jk,dis⟩ := ha u v uv e
  refine ⟨Or.inr (Or.inr ⟨_,_,i,j,k,along_map f hf hi,along_map f hf hj,
    along_map f hf hk,ij,jk,disjoint_map f hf dis,rfl⟩), ?_, ?_⟩
  · intro w hw
    exact (h.2 u v uv e).2.1 w ((triple_map_iff f hf _ _ _ _ _).mp hw)
  · intro s t st g ne z hz hz'
    let S : Set Point := {q | ∃ w, (w = u ∨ w = v) ∧ (w = s ∨ w = t) ∧ q = p w}
    have single : ∀ x y, x ∈ S → y ∈ S → x = y := by
      intro x y hx hy
      obtain ⟨a,au,as',rfl⟩ := hx
      obtain ⟨b,bu,bs,rfl⟩ := hy
      congr 1
      rcases au with rfl|rfl <;> rcases bu with rfl|rfl
      · rfl
      · rcases as' with h1|h1 <;> rcases bs with h2|h2
        all_goals first | omega | exact False.elim (ne (Prod.ext h1 h2))
      · rcases as' with h1|h1 <;> rcases bs with h2|h2
        all_goals first | omega | exact False.elim (ne (Prod.ext h2 h1))
      · rfl
    obtain ⟨q,qs,hzq⟩ := triple_intersection_map f hf S
      (fun q qa qb => (h.2 u v uv e).2.2 s t st g ne q qa qb) single hz hz'
    obtain ⟨w,wu,ws,rfl⟩ := qs
    exact ⟨w,wu,ws,hzq⟩

/-- Signed vertical terminal ray clearance survives coordinate stretching,
even when the coordinate maps omit integer values. -/
lemma ray_map {p a b z : Point} (up : Bool)
    (h : ∀ q : Point, q 0 = p 0 → q 1 = p 1 →
      (if up then p 2 ≤ q 2 else q 2 ≤ p 2) → q ∈ seg a b → q = p)
    (hx : z 0 = pt f p 0) (hy : z 1 = pt f p 1)
    (hz : if up then pt f p 2 ≤ z 2 else z 2 ≤ pt f p 2)
    (hm : z ∈ seg (pt f a) (pt f b)) : z = pt f p := by
  have range0 : lo a b 0 ≤ p 0 ∧ p 0 ≤ hi a b 0 := by
    have h0 := hm 0
    change lo (pt f a) (pt f b) 0 ≤ z 0 ∧ z 0 ≤ hi (pt f a) (pt f b) 0 at h0
    rw [hx, lo_map f hf, hi_map f hf] at h0
    exact ⟨(hf 0).le_iff_le.mp h0.1,(hf 0).le_iff_le.mp h0.2⟩
  have range1 : lo a b 1 ≤ p 1 ∧ p 1 ≤ hi a b 1 := by
    have h1 := hm 1
    change lo (pt f a) (pt f b) 1 ≤ z 1 ∧ z 1 ≤ hi (pt f a) (pt f b) 1 at h1
    rw [hy, lo_map f hf, hi_map f hf] at h1
    exact ⟨(hf 1).le_iff_le.mp h1.1,(hf 1).le_iff_le.mp h1.2⟩
  have range2 := hm 2
  change lo (pt f a) (pt f b) 2 ≤ z 2 ∧ z 2 ≤ hi (pt f a) (pt f b) 2 at range2
  rw [lo_map f hf, hi_map f hf] at range2
  let q : Point := fun i => if i = 2 then (if up then hi a b i else lo a b i) else p i
  have q0 : q 0 = p 0 := by simp [q]
  have q1 : q 1 = p 1 := by simp [q]
  have qmem : q ∈ seg a b := by
    intro i
    change lo a b i ≤ q i ∧ q i ≤ hi a b i
    fin_cases i
    · change lo a b 0 ≤ q 0 ∧ q 0 ≤ hi a b 0; rw [q0]; exact range0
    · change lo a b 1 ≤ q 1 ∧ q 1 ≤ hi a b 1; rw [q1]; exact range1
    · change lo a b 2 ≤ q 2 ∧ q 2 ≤ hi a b 2
      cases up <;> simp [q,lo,hi]
  have qdir : if up then p 2 ≤ q 2 else q 2 ≤ p 2 := by
    cases up
    · simp only [Bool.false_eq_true, if_false, q, if_pos rfl] at hz ⊢
      exact (hf 2).le_iff_le.mp (range2.1.trans hz)
    · simp only [if_true, q, if_pos rfl] at hz ⊢
      exact (hf 2).le_iff_le.mp (hz.trans range2.2)
  have eq := congrFun (h q q0 q1 qdir qmem) 2
  funext i
  fin_cases i
  · exact hx
  · exact hy
  · cases up
    · simp [q] at eq
      simp only [Bool.false_eq_true, if_false] at hz
      rw [eq] at range2
      exact le_antisymm hz range2.1
    · simp [q] at eq
      simp only [if_true] at hz
      rw [eq] at range2
      exact le_antisymm range2.2 hz

lemma triple_ray_map {p a c d b z : Point} (up : Bool)
    (h : ∀ q : Point, q 0 = p 0 → q 1 = p 1 →
      (if up then p 2 ≤ q 2 else q 2 ≤ p 2) → q ∈ triple a c d b → q = p)
    (hx : z 0 = pt f p 0) (hy : z 1 = pt f p 1)
    (hz : if up then pt f p 2 ≤ z 2 else z 2 ≤ pt f p 2)
    (hm : z ∈ triple (pt f a) (pt f c) (pt f d) (pt f b)) : z = pt f p := by
  rcases hm with (hm|hm)|hm
  · exact ray_map f hf up (fun q qx qy qz m => h q qx qy qz (Or.inl (Or.inl m))) hx hy hz hm
  · exact ray_map f hf up (fun q qx qy qz m => h q qx qy qz (Or.inl (Or.inr m))) hx hy hz hm
  · exact ray_map f hf up (fun q qx qy qz m => h q qx qy qz (Or.inr m)) hx hy hz hm

end OrthStretch

-- Module CliqueBlocks

namespace OrthClique
open Finset SimpleGraph
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
def Six (C : Finset (Fin n)) : Prop :=
  C.card = 6 ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y

lemma union_neighbors {C D : Finset (Fin n)} (c : Six G C) (d : Six G D)
    {v : Fin n} (hv : v ∈ C ∩ D) : (C ∪ D).erase v ⊆ G.neighborFinset v := by
  intro x hx
  obtain ⟨hxv,hx⟩ := mem_erase.mp hx
  obtain ⟨hvc,hvd⟩ := mem_inter.mp hv
  rw [mem_neighborFinset]
  rcases mem_union.mp hx with hc|hd
  · exact c.2 v hvc x hc hxv.symm
  · exact d.2 v hvd x hd hxv.symm

lemma union_bound (degree : G.maxDegree ≤ 6) {C D : Finset (Fin n)} (c : Six G C)
    (d : Six G D) (meet : (C ∩ D).Nonempty) :
    (C ∪ D).card ≤ 7 := by
  obtain ⟨v,hv⟩ := meet
  have h := card_le_card (union_neighbors G c d hv)
  rw [card_neighborFinset_eq_degree] at h
  have h2 := G.degree_le_maxDegree v
  have hv' := mem_union_left D (mem_inter.mp hv).1
  have h3 := card_erase_add_one hv'
  omega

lemma inter_bound (degree : G.maxDegree ≤ 6) {C D : Finset (Fin n)} (c : Six G C)
    (d : Six G D) (meet : (C ∩ D).Nonempty) :
    5 ≤ (C ∩ D).card := by
  have h := union_bound G degree c d meet
  have h2 := card_union_add_card_inter C D
  have hc := c.1
  have hd := d.1
  omega

lemma distinct_union (degree : G.maxDegree ≤ 6) {C D : Finset (Fin n)}
    (c : Six G C) (d : Six G D) (meet : (C ∩ D).Nonempty) (ne : C ≠ D) :
    (C ∪ D).card = 7 ∧ (C ∩ D).card = 5 := by
  have h := union_bound G degree c d meet
  have h2 := card_union_add_card_inter C D
  have hc := c.1
  have hd := d.1
  have hlt : 6 < (C ∪ D).card := by
    by_contra h'
    have hC : C = C ∪ D := eq_of_subset_of_card_le (subset_union_left) (by omega)
    have hD : D = C ∪ D := eq_of_subset_of_card_le (subset_union_right) (by omega)
    exact ne (hC.trans hD.symm)
  omega

lemma saturated (degree : G.maxDegree ≤ 6) {C D : Finset (Fin n)}
    (c : Six G C) (d : Six G D) (ne : C ≠ D) {v : Fin n} (hv : v ∈ C ∩ D) :
    G.neighborFinset v = (C ∪ D).erase v := by
  have h := distinct_union G degree c d ⟨v,hv⟩ ne
  have h2 := card_erase_add_one (mem_union_left D (mem_inter.mp hv).1)
  have h3 := G.degree_le_maxDegree v
  apply (eq_of_subset_of_card_le (union_neighbors G c d hv) _).symm
  rw [card_neighborFinset_eq_degree]
  omega

lemma meets_union_closed (degree : G.maxDegree ≤ 6) {C D E : Finset (Fin n)}
    (c : Six G C) (d : Six G D) (e : Six G E) (ne : C ≠ D)
    (meet : (C ∩ D).Nonempty) (me : (E ∩ (C ∪ D)).Nonempty) : E ⊆ C ∪ D := by
  obtain ⟨v,hv⟩ := me
  have he := (mem_inter.mp hv).1
  have hi : 5 ≤ (E ∩ C).card ∨ 5 ≤ (E ∩ D).card := by
    rcases mem_union.mp (mem_inter.mp hv).2 with hc|hd
    · exact Or.inl (inter_bound G degree e c ⟨v,mem_inter.mpr ⟨he,hc⟩⟩)
    · exact Or.inr (inter_bound G degree e d ⟨v,mem_inter.mpr ⟨he,hd⟩⟩)
  have count := (distinct_union G degree c d meet ne).2
  have common : (E ∩ (C ∩ D)).Nonempty := by
    have aux {A B : Finset (Fin n)} (hA : A.card = 6) (hB : B.card = 5)
        (hsub : B ⊆ A) (hE : 5 ≤ (E ∩ A).card) : (E ∩ B).Nonempty := by
      by_contra hnone
      have hdis : Disjoint (E ∩ A) B := by
        rw [Finset.disjoint_left]
        intro x hx hb
        exact hnone ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,hb⟩⟩
      have hcard := card_union_of_disjoint hdis
      have hs : (E ∩ A) ∪ B ⊆ A := union_subset inter_subset_right hsub
      have hh := card_le_card hs
      omega
    rcases hi with hc|hd
    · exact aux c.1 count inter_subset_left hc
    · exact aux d.1 count inter_subset_right hd
  obtain ⟨w,hw⟩ := common
  have hws := (mem_inter.mp hw).2
  have sat := saturated G degree c d ne hws
  intro x hx
  by_cases eq : x = w
  · exact eq.symm ▸ mem_union_left D (mem_inter.mp hws).1
  · have a := e.2 w (mem_inter.mp hw).1 x hx (Ne.symm eq)
    have am : x ∈ G.neighborFinset w := by simpa only [mem_neighborFinset] using a
    rw [sat] at am
    exact (mem_erase.mp am).2

/-- A block consists of a six-clique or two intersecting distinct six-cliques. -/
def Block (S : Finset (Fin n)) : Prop :=
  Six G S ∨ ∃ C D, Six G C ∧ Six G D ∧ C ≠ D ∧ (C ∩ D).Nonempty ∧ S = C ∪ D

def ClosedBlock (S : Finset (Fin n)) : Prop :=
  Block G S ∧ ∀ E, Six G E → (E ∩ S).Nonempty → E ⊆ S

lemma exists_closed (degree : G.maxDegree ≤ 6) {C : Finset (Fin n)} (hc : Six G C) :
    ∃ S, ClosedBlock G S ∧ C ⊆ S := by
  classical
  by_cases h : ∃ D, Six G D ∧ C ≠ D ∧ (C ∩ D).Nonempty
  · obtain ⟨D,hd,ne,me⟩ := h
    exact ⟨C ∪ D,⟨Or.inr ⟨C,D,hc,hd,ne,me,rfl⟩,
      fun E he m => meets_union_closed G degree hc hd he ne me m⟩,subset_union_left⟩
  · refine ⟨C,⟨Or.inl hc,?_⟩,Subset.rfl⟩
    intro E he me
    by_cases eq : C = E
    · exact eq.symm ▸ Subset.rfl
    · exact (h ⟨E,he,eq,by rwa [inter_comm]⟩).elim

lemma block_cover {S : Finset (Fin n)} (h : Block G S) {v : Fin n} (hv : v ∈ S) :
    ∃ C, Six G C ∧ v ∈ C ∧ C ⊆ S := by
  rcases h with h|⟨C,D,hc,hd,ne,m,rfl⟩
  · exact ⟨S,h,hv,Subset.rfl⟩
  · rcases mem_union.mp hv with a|b
    · exact ⟨C,hc,a,subset_union_left⟩
    · exact ⟨D,hd,b,subset_union_right⟩

lemma closed_disjoint_or_equal {S T : Finset (Fin n)} (hs : ClosedBlock G S)
    (ht : ClosedBlock G T) (me : (S ∩ T).Nonempty) : S = T := by
  have aux {S T : Finset (Fin n)} (hs : ClosedBlock G S)
      (ht : ClosedBlock G T) (me : (S ∩ T).Nonempty) : S ⊆ T := by
    obtain ⟨v,hv⟩ := me
    rcases hs.1 with hc|⟨C,D,hc,hd,ne,m,rfl⟩
    · exact ht.2 _ hc ⟨v,hv⟩
    · have hvt := (mem_inter.mp hv).2
      rcases mem_union.mp (mem_inter.mp hv).1 with hvc|hvd
      · have sc := ht.2 C hc ⟨v,mem_inter.mpr ⟨hvc,hvt⟩⟩
        obtain ⟨w,hw⟩ := m
        have sd := ht.2 D hd ⟨w,mem_inter.mpr ⟨(mem_inter.mp hw).2,sc (mem_inter.mp hw).1⟩⟩
        exact union_subset sc sd
      · have sd := ht.2 D hd ⟨v,mem_inter.mpr ⟨hvd,hvt⟩⟩
        obtain ⟨w,hw⟩ := m
        have sc := ht.2 C hc ⟨w,mem_inter.mpr ⟨(mem_inter.mp hw).1,sd (mem_inter.mp hw).2⟩⟩
        exact union_subset sc sd
  exact le_antisymm (aux hs ht me) (aux ht hs (by rwa [inter_comm]))

/-- The six-clique cover canonically partitions into closed blocks of size six
or seven; meeting blocks are equal. -/
theorem partition (degree : G.maxDegree ≤ 6)
    (cover : ∀ v, ∃ C, Six G C ∧ v ∈ C) :
    ∃ blk : Fin n → Finset (Fin n),
      (∀ v, ClosedBlock G (blk v) ∧ v ∈ blk v) ∧
      ∀ u v, u ∈ blk v ↔ blk u = blk v := by
  classical
  have h : ∀ v, ∃ S, ClosedBlock G S ∧ v ∈ S := by
    intro v
    obtain ⟨C,hC,hv⟩ := cover v
    obtain ⟨S,hS,hsub⟩ := exists_closed G degree hC
    exact ⟨S,hS,hsub hv⟩
  choose blk hblk using h
  refine ⟨blk,hblk,?_⟩
  intro u v
  exact ⟨fun hu => closed_disjoint_or_equal G (hblk u).1 (hblk v).1
    ⟨u,mem_inter.mpr ⟨(hblk u).2,hu⟩⟩,fun eq => eq ▸ (hblk u).2⟩

/-- A vertex in a closed clique block has at most one neighbor outside it. -/
theorem external_unique (degree : G.maxDegree ≤ 6)
    {S : Finset (Fin n)} (hS : Block G S) {v x y : Fin n}
    (hv : v ∈ S) (hx : x ∉ S) (hy : y ∉ S) (ex : G.Adj v x) (ey : G.Adj v y) :
    x = y := by
  obtain ⟨C,hc,vc,sub⟩ := block_cover G hS hv
  by_contra ne
  have hcx : x ∉ C.erase v := fun h => hx (sub (mem_erase.mp h).2)
  have hcy : y ∉ C.erase v := fun h => hy (sub (mem_erase.mp h).2)
  have hh : insert x (insert y (C.erase v)) ⊆ G.neighborFinset v := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · simpa only [mem_neighborFinset] using ex
    · rcases mem_insert.mp h with rfl|h
      · simpa only [mem_neighborFinset] using ey
      · rw [mem_neighborFinset]
        exact hc.2 v vc w (mem_erase.mp h).2 (mem_erase.mp h).1.symm
  have bound := card_le_card hh
  rw [card_neighborFinset_eq_degree, card_insert_of_notMem, card_insert_of_notMem hcy] at bound
  · have hc1 := hc.1
    have hc2 := card_erase_add_one vc
    have hd := G.degree_le_maxDegree v
    omega
  · simp [ne,hcx]

/-- A seven-vertex block has at most a single absent internal edge;
its two exceptional endpoints are the only possible external terminals. -/
theorem seven_structure (degree : G.maxDegree ≤ 6) {C D : Finset (Fin n)}
    (c : Six G C) (d : Six G D) (ne : C ≠ D) (me : (C ∩ D).Nonempty) :
    ∃ a b : Fin n, a ≠ b ∧ C \ D = {a} ∧ D \ C = {b} ∧
      (C ∪ D).card = 7 ∧
      (∀ x ∈ C ∪ D, ∀ y ∈ C ∪ D, x ≠ y →
        ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → G.Adj x y) ∧
      (∀ x ∈ C ∪ D, x ≠ a → x ≠ b → ∀ y, G.Adj x y → y ∈ C ∪ D) := by
  have counts := distinct_union G degree c d me ne
  have count := counts.2
  have hC := c.1
  have hD := d.1
  have left : (C \ D).card = 1 := by rw [card_sdiff,inter_comm D C,hC,count]
  have right : (D \ C).card = 1 := by rw [card_sdiff,hD,count]
  obtain ⟨a,ha⟩ := card_eq_one.mp left
  obtain ⟨b,hb⟩ := card_eq_one.mp right
  have am : a ∈ C \ D := by rw [ha]; simp
  have bm : b ∈ D \ C := by rw [hb]; simp
  refine ⟨a,b,fun eq => (mem_sdiff.mp am).2 (eq.symm ▸ (mem_sdiff.mp bm).1),ha,hb,counts.1,?_,?_⟩
  · intro x hx y hy xy exc
    by_cases xc : x ∈ C
    · by_cases yc : y ∈ C
      · exact c.2 x xc y yc xy
      · have yd := (mem_union.mp hy).resolve_left yc
        by_cases xd : x ∈ D
        · exact d.2 x xd y yd xy
        · have xa : x = a := by have := mem_sdiff.mpr ⟨xc,xd⟩; rwa [ha,mem_singleton] at this
          have yb : y = b := by have := mem_sdiff.mpr ⟨yd,yc⟩; rwa [hb,mem_singleton] at this
          exact (exc (Or.inl ⟨xa,yb⟩)).elim
    · have xd := (mem_union.mp hx).resolve_left xc
      by_cases yd : y ∈ D
      · exact d.2 x xd y yd xy
      · have yc := (mem_union.mp hy).resolve_right yd
        have xb : x = b := by have := mem_sdiff.mpr ⟨xd,xc⟩; rwa [hb,mem_singleton] at this
        have ya : y = a := by have := mem_sdiff.mpr ⟨yc,yd⟩; rwa [ha,mem_singleton] at this
        exact (exc (Or.inr ⟨xb,ya⟩)).elim
  · intro x hx xa xb y adj
    have xc : x ∈ C := by
      by_contra h
      have hm := mem_sdiff.mpr ⟨(mem_union.mp hx).resolve_left h,h⟩
      rw [hb,mem_singleton] at hm
      exact xb hm
    have xd : x ∈ D := by
      by_contra h
      have hm := mem_sdiff.mpr ⟨xc,h⟩
      rw [ha,mem_singleton] at hm
      exact xa hm
    have sat := saturated G degree c d ne (mem_inter.mpr ⟨xc,xd⟩)
    have hm : y ∈ G.neighborFinset x := by simpa only [mem_neighborFinset] using adj
    rw [sat] at hm
    exact (mem_erase.mp hm).2

end OrthClique

-- Module PairOrientation

namespace PairOrientation
open Equiv Equiv.Perm Finset
variable {T : Type*} [Fintype T] [LinearOrder T]

/-- Two fixed-point-free involutions on a finite set admit a common
two-coloring with both involutions reversing colors. In a half-edge graph
the local pairing and edge pairing are the two involutions. -/
theorem orient (A B : Perm T)
    (ha : Function.Involutive A) (hb : Function.Involutive B)
    (hfa : ∀ x, A x ≠ x) (hfb : ∀ x, B x ≠ x) :
    ∃ s : T → Bool, (∀ x, s (A x) = !s x) ∧ ∀ x, s (B x) = !s x := by
  classical
  let P := A * B
  have ainv : A⁻¹ = A := by
    ext x
    apply A.injective
    simp [ha x]
  have binv : B⁻¹ = B := by
    ext x
    apply B.injective
    simp [hb x]
  have conj : A * P * A⁻¹ = P⁻¹ := by
    simp [P, mul_assoc, ainv, binv, ← mul_assoc, show A * A = 1 by ext x; exact ha x]
  have commute (k : Int) : A * P ^ k = P ^ (-k) * A := by
    have q := conj_zpow (a := A) (b := P) (i := k)
    rw [conj, inv_zpow, ← zpow_neg] at q
    calc
      A * P ^ k = (A * P ^ k * A⁻¹) * A := by group
      _ = P ^ (-k) * A := by rw [q]
  have apply_commute (k : Int) (x : T) :
      A ((P ^ k) x) = (P ^ (-k)) (A x) := congrFun (congrArg DFunLike.coe (commute k)) x
  have Papply (x : T) : P x = A (B x) := rfl
  have Bapply (x : T) : B x = A (P x) := by simp [Papply,ha x,ha (B x)]
  have dis (x : T) : ¬ P.SameCycle x (A x) := by
    rintro ⟨k,hk⟩
    let t := k / 2
    have two : k = 2*t ∨ k = 2*t+1 := by
      dsimp [t]
      omega
    rcases two with h|h
    · have q : A ((P ^ t) x) = (P ^ t) x := by
        rw [apply_commute, ← hk, ← mul_apply, ← zpow_add]
        congr 2
        omega
      exact hfa _ q
    · have q : B ((P ^ t) x) = (P ^ t) x := by
        rw [Bapply]
        have step : P ((P ^ t) x) = (P ^ (1+t)) x := by
          rw [zpow_add, zpow_one, mul_apply]
          rfl
        rw [step, apply_commute, ← hk, ← mul_apply, ← zpow_add]
        congr 2
        omega
      exact hfb _ q
  let orbit (x : T) := univ.filter (P.SameCycle x)
  have nonempty (x : T) : (orbit x).Nonempty :=
    ⟨x,mem_filter.mpr ⟨mem_univ _,SameCycle.refl _ _⟩⟩
  let rep (x : T) : T := (orbit x).min' (nonempty x)
  have memrep (x : T) : P.SameCycle x (rep x) :=
    (mem_filter.mp (min'_mem _ _)).2
  have rep_eq {x y : T} (h : P.SameCycle x y) : rep x = rep y := by
    have he : orbit x = orbit y := by
      ext z
      simp only [orbit,mem_filter,mem_univ,true_and]
      exact ⟨h.symm.trans,h.trans⟩
    simp only [rep,he]
  have rep_ne (x : T) : rep x ≠ rep (A x) := by
    intro h
    exact dis x ((memrep x).trans (h.symm ▸ (memrep (A x)).symm))
  have repP (x : T) : rep (P x) = rep x :=
    rep_eq ((SameCycle.refl P x).apply_left)
  let s : T → Bool := fun x => decide (rep x < rep (A x))
  have opposite (x : T) : decide (rep (A x) < rep x) = !decide (rep x < rep (A x)) := by
    rcases lt_or_gt_of_ne (rep_ne x) with h|h
    · simp [h,not_lt_of_ge h.le]
    · simp [h,not_lt_of_ge h.le]
  have flipA (x : T) : s (A x) = !s x := by
    simpa only [s,ha x] using opposite x
  have flipB (x : T) : s (B x) = !s x := by
    have h1 : rep (A (B x)) = rep x := repP x
    have h2 : rep (B x) = rep (A x) := by
      have q := repP (B x)
      rw [Papply,hb x] at q
      exact q.symm
    simpa only [s,h1,h2] using opposite x
  exact ⟨s,flipA,flipB⟩

end PairOrientation

-- Module RegularFactors

namespace RegularFactors
open Finset
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
variable (src tgt : E → V)

lemma count_fibers (U : Finset E) (g : E → V) (S : Finset V) (k : Nat)
    (h : ∀ v, (U.filter (fun e => g e = v)).card = k) :
    (U.filter (fun e => g e ∈ S)).card = S.card*k := by
  have eq : U.filter (fun e => g e ∈ S) =
      S.biUnion (fun v => U.filter (fun e => g e = v)) := by
    ext e
    simp only [mem_filter,mem_biUnion]
    constructor
    · rintro ⟨he,hs⟩
      exact ⟨g e,hs,he,rfl⟩
    · rintro ⟨v,hv,he,rfl⟩
      exact ⟨he,hv⟩
  rw [eq,card_biUnion]
  · simp [h]
  · intro a ha b hb ne
    change Disjoint (U.filter (fun e => g e = a)) (U.filter (fun e => g e = b))
    rw [Finset.disjoint_left]
    intro e ea eb
    exact ne ((mem_filter.mp ea).2.symm.trans (mem_filter.mp eb).2)

/-- A positive regular directed multigraph admits a set of edges
with one entering and one leaving every vertex (loops are allowed). -/
theorem one_factor (U : Finset E) (k : Nat) (hk : 0 < k)
    (hs : ∀ v, (U.filter (fun e => src e = v)).card = k)
    (ht : ∀ v, (U.filter (fun e => tgt e = v)).card = k) :
    ∃ M : Finset E, M ⊆ U ∧
      (∀ v, (M.filter (fun e => src e = v)).card = 1) ∧
      ∀ v, (M.filter (fun e => tgt e = v)).card = 1 := by
  classical
  let T := fun v => (U.filter (fun e => src e = v)).image tgt
  have hall (S : Finset V) : S.card ≤ (S.biUnion T).card := by
    have incl : U.filter (fun e => src e ∈ S) ⊆ U.filter (fun e => tgt e ∈ S.biUnion T) := by
      intro e h
      obtain ⟨hU,hS⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hU,mem_biUnion.mpr ⟨src e,hS,mem_image.mpr ⟨e,mem_filter.mpr ⟨hU,rfl⟩,rfl⟩⟩⟩
    have le := card_le_card incl
    rw [count_fibers U src S k hs,count_fibers U tgt (S.biUnion T) k ht] at le
    exact Nat.le_of_mul_le_mul_right le hk
  obtain ⟨f,fi,fh⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have fs : Function.Surjective f := Finite.surjective_of_injective fi
  have choice : ∀ v, ∃ e ∈ U, src e = v ∧ tgt e = f v := by
    intro v
    obtain ⟨e,he,hf⟩ := mem_image.mp (fh v)
    exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2,hf⟩
  choose e eu es et using choice
  let M := univ.image e
  have inc : M ⊆ U := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact eu v
  refine ⟨M,inc,?_,?_⟩
  · intro v
    have eq : M.filter (fun x => src x = v) = {e v} := by
      ext x
      simp only [M,mem_filter,mem_image,mem_univ,true_and,mem_singleton]
      constructor
      · rintro ⟨⟨w,rfl⟩,h⟩
        rw [es w] at h
        subst w
        rfl
      · rintro rfl
        exact ⟨⟨v,rfl⟩,es v⟩
    simp [eq]
  · intro v
    obtain ⟨w,hw⟩ := fs v
    have eq : M.filter (fun x => tgt x = v) = {e w} := by
      ext x
      simp only [M,mem_filter,mem_image,mem_univ,true_and,mem_singleton]
      constructor
      · rintro ⟨⟨a,rfl⟩,h⟩
        have eq := fi ((et a).symm.trans (h.trans hw.symm))
        subst a
        rfl
      · rintro rfl
        exact ⟨⟨w,rfl⟩,(et w).trans hw⟩
    simp [eq]

lemma remove_count (U M : Finset E) (g : E → V) (k : Nat)
    (inc : M ⊆ U) (hu : ∀ v, (U.filter (fun e => g e = v)).card = k+1)
    (hm : ∀ v, (M.filter (fun e => g e = v)).card = 1) :
    ∀ v, ((U \ M).filter (fun e => g e = v)).card = k := by
  intro v
  have eq : (U \ M).filter (fun e => g e = v) =
      U.filter (fun e => g e = v) \ M.filter (fun e => g e = v) := by
    ext e
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [eq,card_sdiff_of_subset]
  · rw [hu,hm]
    omega
  · exact filter_subset_filter _ inc

/-- A k-regular directed multigraph can be split into k permutation factors.
The color of every edge is below k, and distinct edges at a common source
or common target get distinct colors. -/
theorem color (U : Finset E) (k : Nat)
    (hs : ∀ v, (U.filter (fun e => src e = v)).card = k)
    (ht : ∀ v, (U.filter (fun e => tgt e = v)).card = k) :
    ∃ c : E → Nat, (∀ e ∈ U, c e < k) ∧
      ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (src a = src b ∨ tgt a = tgt b) → c a ≠ c b := by
  classical
  induction k generalizing U with
  | zero =>
    have empty : U = ∅ := by
      by_contra ne
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ne
      have h : 0 < (U.filter (fun e => src e = src x)).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
      rw [hs (src x)] at h
      omega
    subst U
    exact ⟨fun _ => 0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨M,inc,ms,mt⟩ := one_factor src tgt U (k+1) (by omega) hs ht
    obtain ⟨c,hc,hsep⟩ := ih (U \ M) (remove_count U M src k inc hs ms)
      (remove_count U M tgt k inc ht mt)
    let d := fun e => if e ∈ M then k else c e
    refine ⟨d,?_,?_⟩
    · intro x hx
      by_cases h : x ∈ M
      · simp [d,h]
      · simp [d,h]
        exact (hc x (mem_sdiff.mpr ⟨hx,h⟩)).le
    · intro a ha b hb ne e
      have one : ∀ (g : E → V), (∀ v, (M.filter (fun e => g e = v)).card = 1) →
          a ∈ M → b ∈ M → g a = g b → False := by
        intro g hg am bm eq
        have sub : ({a,b} : Finset E) ⊆ M.filter (fun e => g e = g a) := by
          intro x hx
          rcases mem_insert.mp hx with rfl|h
          · exact mem_filter.mpr ⟨am,rfl⟩
          · rw [mem_singleton] at h
            subst x
            exact mem_filter.mpr ⟨bm,eq.symm⟩
        have ctr := card_le_card sub
        rw [hg,card_insert_of_notMem (by simpa using ne),card_singleton] at ctr
        omega
      by_cases am : a ∈ M <;> by_cases bm : b ∈ M
      · exact False.elim (e.elim (one src ms am bm) (one tgt mt am bm))
      · simp [d,am,bm]
        exact (hc b (mem_sdiff.mpr ⟨hb,bm⟩)).ne.symm
      · simp [d,am,bm]
        exact (hc a (mem_sdiff.mpr ⟨ha,am⟩)).ne
      · simpa [d,am,bm] using hsep a (mem_sdiff.mpr ⟨ha,am⟩) b (mem_sdiff.mpr ⟨hb,bm⟩) ne e

end RegularFactors

-- Module IntStretch

namespace IntStretch
open Finset

set_option maxHeartbeats 1000000 in
/-- Exact extension from finite stretched integer anchor values. The target
gaps are at least the original gaps. The map is strictly increasing on all
integers, not merely on the finite set of drawing coordinates. -/
theorem extend (A : Finset Int) (target : Int → Int)
    (h : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → target a - a ≤ target b - b) :
    ∃ f : Int → Int, StrictMono f ∧ ∀ a ∈ A, f a = target a := by
  classical
  by_cases ne : A.Nonempty
  · let delta := fun a => target a - a
    let d := (A.image delta).min' (ne.image delta)
    let offsets (x : Int) := insert d ((A.filter (fun a => a ≤ x)).image delta)
    have nonempty (x : Int) : (offsets x).Nonempty := ⟨d,mem_insert_self _ _⟩
    let g := fun x => (offsets x).max' (nonempty x)
    have mono : Monotone g := by
      intro a b le
      apply max'_le
      intro t ht
      apply le_max'
      rcases mem_insert.mp ht with eq|m
      · exact mem_insert.mpr (Or.inl eq)
      · obtain ⟨c,hc,rfl⟩ := mem_image.mp m
        exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨c,mem_filter.mpr
          ⟨(mem_filter.mp hc).1,(mem_filter.mp hc).2.trans le⟩,rfl⟩))
    have at_anchor (a : Int) (ha : a ∈ A) : g a = delta a := by
      apply le_antisymm
      · apply max'_le
        intro t ht
        rcases mem_insert.mp ht with eq|m
        · rw [eq]
          exact min'_le _ _ (mem_image.mpr ⟨a,ha,rfl⟩)
        · obtain ⟨c,hc,rfl⟩ := mem_image.mp m
          exact h c (mem_filter.mp hc).1 a ha (mem_filter.mp hc).2
      · have m : delta a ∈ offsets a := mem_insert.mpr (Or.inr
          (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,le_rfl⟩,rfl⟩))
        exact le_max' (offsets a) (delta a) m
    refine ⟨fun x => x+g x,?_ ,?_⟩
    · intro a b ab
      exact add_lt_add_of_lt_of_le ab (mono ab.le)
    · intro a ha
      change a + g a = target a
      rw [at_anchor a ha]
      change a + (target a-a) = target a
      omega
  · exact ⟨id,strictMono_id,fun a ha => (ne ⟨a,ha⟩).elim⟩

end IntStretch

-- Module CycleSigns

namespace CycleSigns
open Equiv Equiv.Perm Finset
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Every permutation (including loops) admits alternating outgoing port
signs except for a same-sign transition at a cycle's smallest vertex.
A positive outgoing port uses true. The incoming port is its negation.
Consequently the only opposite-end edge is directed from a negative port
at a larger vertex to a positive port at a smaller one. -/
theorem signs (P : Perm V) : ∃ s : V → Bool,
    ∀ x, s x = s (P x) → s x = false ∧ P x ≤ x := by
  classical
  let orbit (x : V) := univ.filter (P.SameCycle x)
  have hne (x : V) : (orbit x).Nonempty :=
    ⟨x,mem_filter.mpr ⟨mem_univ _,SameCycle.refl _ _⟩⟩
  let rep (x : V) := (orbit x).min' (hne x)
  have hrep (x : V) : P.SameCycle x (rep x) :=
    (mem_filter.mp (min'_mem _ _)).2
  have rle (x : V) : rep x ≤ x := min'_le _ _ (mem_filter.mpr ⟨mem_univ _,SameCycle.refl _ _⟩)
  have same_rep (x : V) : rep (P x) = rep x := by
    have eq : orbit (P x) = orbit x := by
      ext z
      simp only [orbit,mem_filter,mem_univ,true_and,sameCycle_apply_left]
    simp only [rep,eq]
  have reach (x : V) : ∃ k : Nat, (P ^ k) (rep x) = x :=
    (hrep x).symm.exists_nat_pow_eq
  let rank (x : V) := Nat.find (reach x)
  have hrank (x : V) : (P ^ rank x) (rep x) = x := Nat.find_spec (reach x)
  have rzero (x : V) (hx : x = rep x) : rank x = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.find_min'
    simpa using hx.symm
  have rstep (x : V) (h : P x ≠ rep x) : rank (P x) = rank x + 1 := by
    apply le_antisymm
    · apply Nat.find_min'
      rw [same_rep,pow_succ',mul_apply,hrank x]
    · have pos : 0 < rank (P x) := by
        by_contra hn
        have z : rank (P x) = 0 := by omega
        have q := hrank (P x)
        rw [z,pow_zero,one_apply,same_rep] at q
        exact h q.symm
      have e : (P ^ (rank (P x)-1)) (rep x) = x := by
        apply P.injective
        have q := hrank (P x)
        rw [same_rep] at q
        have hh : rank (P x) = (rank (P x)-1)+1 := by omega
        conv at q => lhs; rw [hh,pow_succ',mul_apply]
        exact q
      have le := Nat.find_min' (reach x) e
      change rank x ≤ rank (P x)-1 at le
      omega
  let s : V → Bool := fun x => decide (rank x % 2 = 1)
  refine ⟨s,?_⟩
  intro x eq
  by_cases h : P x = rep x
  · have hx : P x = rep (P x) := h.trans (same_rep x).symm
    have z := rzero (P x) hx
    have fp : s (P x) = false := by simp [s,z]
    exact ⟨eq.trans fp,h ▸ rle x⟩
  · have step := rstep x h
    have opp : s x ≠ s (P x) := by
      simp only [s,step]
      by_cases even : rank x % 2 = 1
      · have odd : (rank x + 1) % 2 ≠ 1 := by omega
        simp [even,odd]
      · have odd : (rank x + 1) % 2 = 1 := by omega
        simp [even,odd]
    exact (opp eq).elim

end CycleSigns

-- Module SlotOrder

namespace OrthSlot
open Equiv
variable {n : Nat} (P : Fin 3 → Equiv.Perm (Fin n)) (s : Fin 3 → Fin n → Bool)

def source (f : Fin 3) (v : Fin n) (out : Bool) : Fin n :=
  if out then v else (P f).symm v
def target (f : Fin 3) (v : Fin n) (out : Bool) : Fin n :=
  P f (source P f v out)
def sign (f : Fin 3) (v : Fin n) (out : Bool) : Bool :=
  if out then s f v else !(s f v)
def group (f : Fin 3) : Int := if f = 0 then 0 else 1
def cat (f : Fin 3) (v : Fin n) (out : Bool) : Int :=
  if s f (source P f v out) = s f (target P f v out) then 1
  else if s f (source P f v out) then 2 else 0
def mid (f : Fin 3) (v : Fin n) (out : Bool) : Int :=
  4*((source P f v out : Nat) + (target P f v out : Nat)) +
    if source P f v out = target P f v out then (if out then -1 else 1) else 0
def key (f : Fin 3) (v : Fin n) (out : Bool) : Int :=
  400*(n+1)*group f + 100*(n+1)*cat P s f v out + mid P f v out

lemma group_bounds (f : Fin 3) : 0 ≤ group f ∧ group f ≤ 1 := by
  unfold group
  split <;> omega
lemma cat_bounds (f : Fin 3) (v : Fin n) (out : Bool) :
    0 ≤ cat P s f v out ∧ cat P s f v out ≤ 2 := by
  unfold cat
  split <;> (try split) <;> omega
lemma mid_bounds (f : Fin 3) (v : Fin n) (out : Bool) :
    -1 ≤ mid P f v out ∧ mid P f v out ≤ 8*(n: Int)+1 := by
  have a := (source P f v out).isLt
  have b := (target P f v out).isLt
  unfold mid
  split <;> (try split) <;> omega

lemma group_lt (f g : Fin 3) (v w : Fin n) (o p : Bool) (h : group f < group g) :
    key P s f v o < key P s g w p := by
  have a := group_bounds f
  have b := group_bounds g
  have hf : group f = 0 := by omega
  have hg : group g = 1 := by omega
  have c := cat_bounds P s f v o
  have d := cat_bounds P s g w p
  have e := mid_bounds P f v o
  have j := mid_bounds P g w p
  have c' : 100*((n:Int)+1)*cat P s f v o ≤ 100*((n:Int)+1)*2 := by
    exact mul_le_mul_of_nonneg_left c.2 (by positivity)
  have d' : 0 ≤ 100*((n:Int)+1)*cat P s g w p := mul_nonneg (by positivity) d.1
  unfold key
  rw [hf,hg]
  push_cast
  omega

lemma cat_lt (f g : Fin 3) (v w : Fin n) (o p : Bool) (hg : group f = group g)
    (hc : cat P s f v o < cat P s g w p) :
    key P s f v o < key P s g w p := by
  have e := mid_bounds P f v o
  have j := mid_bounds P g w p
  have hc' : 100*((n:Int)+1)*(cat P s f v o + 1) ≤
      100*((n:Int)+1)*cat P s g w p :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  unfold key
  rw [hg]
  push_cast
  rw [mul_add,mul_one] at hc'
  omega

lemma out_key (f : Fin 3) (v : Fin n) (h : P f v ≠ v) :
    key P s f v true = key P s f (P f v) false := by
  simp [key,cat,mid,source,target,h,Ne.symm h]

theorem order (h : ∀ f v, s f v = s f (P f v) → s f v = false ∧ P f v ≤ v)
    (f g : Fin 3) (v : Fin n) (o p : Bool)
    (hf : sign s f v o = false) (hg : sign s g v p = true)
    (same : group f = group g) :
    key P s f v o < key P s g v p := by
  have neg_props (f : Fin 3) (o : Bool) (hz : sign s f v o = false) :
      cat P s f v o ≤ 1 ∧ (cat P s f v o = 1 → mid P f v o < 8*(v:Nat)) := by
    cases o
    · have sv : s f v = true := by simpa [sign] using hz
      have he : s f ((P f).symm v) ≠ s f v := by
        intro eq
        have q := h f ((P f).symm v) (by simpa using eq)
        rw [eq,sv] at q
        exact Bool.noConfusion q.1
      have hm : s f ((P f).symm v) = false := by
        cases t : s f ((P f).symm v) <;> simp_all
      simp [cat,source,target,he,hm,sv]
    · have sv : s f v = false := by simpa [sign] using hz
      by_cases he : s f v = s f (P f v)
      · have le := (h f v he).2
        have hle : (P f v).val ≤ v.val := le
        refine ⟨by simp [cat,source,target,he],?_⟩
        intro _
        change 4*((v.val : Int)+((P f v).val : Int)) + (if v = P f v then -1 else 0) < 8*(v.val : Int)
        by_cases eq : v = P f v
        · rw [if_pos eq,← eq]
          omega
        · have lt : (P f v).val < v.val := lt_of_le_of_ne hle (fun a => eq (Fin.ext a.symm))
          rw [if_neg eq]
          omega
      · have hm : s f (P f v) = true := by
          cases t : s f (P f v) <;> simp_all
        simp [cat,source,target,he,sv,hm]
  have pos_props (f : Fin 3) (o : Bool) (hz : sign s f v o = true) :
      1 ≤ cat P s f v o ∧ (cat P s f v o = 1 → 8*(v:Nat) < mid P f v o) := by
    cases o
    · have sv : s f v = false := by simpa [sign] using hz
      by_cases he : s f ((P f).symm v) = s f v
      · have le := (h f ((P f).symm v) (by simpa using he)).2
        have hle : v.val ≤ ((P f).symm v).val := by simpa using le
        refine ⟨by simp [cat,source,target,he],?_⟩
        intro _
        have ht : target P f v false = v := by simp [target,source]
        unfold mid
        rw [ht]
        change 8*(v.val : Int) < 4*((((P f).symm v).val : Int)+(v.val : Int)) + (if (P f).symm v = v then 1 else 0)
        by_cases eq : (P f).symm v = v
        · rw [if_pos eq,eq]
          omega
        · have lt : v.val < ((P f).symm v).val := lt_of_le_of_ne hle (fun a => eq (Fin.ext a.symm))
          rw [if_neg eq]
          omega
      · have hm : s f ((P f).symm v) = true := by
          cases t : s f ((P f).symm v) <;> simp_all
        simp [cat,source,target,he,hm,sv]
    · have sv : s f v = true := by simpa [sign] using hz
      have he : s f v ≠ s f (P f v) := fun eq => by have z := (h f v eq).1; simp [sv] at z
      have hm : s f (P f v) = false := by
        cases t : s f (P f v) <;> simp_all
      simp [cat,source,target,he,sv,hm]
  obtain ⟨nf,nm⟩ := neg_props f o hf
  obtain ⟨pg,pm⟩ := pos_props g p hg
  by_cases equal : cat P s f v o = cat P s g v p
  · have h1 : cat P s f v o = 1 := by omega
    have h2 : cat P s g v p = 1 := by omega
    have l := nm h1
    have r := pm h2
    unfold key
    rw [same,equal]
    omega
  · exact cat_lt P s f g v v o p same (by omega)

end OrthSlot

-- Module PortFactors

namespace PortFactors
open Equiv Finset
abbrev Port (n : Nat) := Fin n × Fin 3 × Bool
variable {n : Nat}

/-- Local involution pairing the six ports into three fixed pairs. -/
def A : Perm (Port n) where
  toFun x := (x.1,x.2.1,!x.2.2)
  invFun x := (x.1,x.2.1,!x.2.2)
  left_inv := by rintro ⟨v,i,o⟩; simp
  right_inv := by rintro ⟨v,i,o⟩; simp

lemma Ainv : Function.Involutive (A (n := n)) := by
  rintro ⟨v,i,o⟩; simp [A]
lemma Afree (x : Port n) : A x ≠ x := by
  rcases x with ⟨v,i,o⟩
  cases o <;> simp [A]

variable (B : Perm (Port n)) (hb : Function.Involutive B) (hfb : ∀ x, B x ≠ x)

include hb hfb in
/-- A fully paired collection of six ports at each vertex splits into three
permutation factors. Each local port is uniquely identified by its factor
and its outgoing/incoming orientation. Parallel edges and loops are allowed. -/
theorem factors :
    ∃ (c : Port n → Fin 3) (out : Port n → Bool) (P : Fin 3 → Perm (Fin n)),
      (∀ x, c (B x) = c x ∧ out (B x) = !out x) ∧
      (∀ x, out x = true → (B x).1 = P (c x) x.1) ∧
      ∀ x y, x.1 = y.1 → c x = c y → out x = out y → x = y := by
  classical
  letI : LinearOrder (Port n) := LinearOrder.lift' (Fintype.equivFin (Port n)) (Fintype.equivFin (Port n)).injective
  obtain ⟨o,oa,ob⟩ := PairOrientation.orient A B Ainv hb Afree hfb
  let U := univ.filter (fun x : Port n => o x = true)
  have memU (x : Port n) : x ∈ U ↔ o x = true := by simp [U]
  let pick (v : Fin n) (i : Fin 3) (b : Bool) : Port n :=
    (v,i,if o (v,i,true) = b then true else false)
  have pick_sign (v : Fin n) (i : Fin 3) (b : Bool) : o (pick v i b) = b := by
    have a := oa (v,i,true)
    change o (v,i,false) = !o (v,i,true) at a
    cases b <;> cases h : o (v,i,true) <;> simp [pick,h,a]
  have pick_unique (x : Port n) : pick x.1 x.2.1 (o x) = x := by
    rcases x with ⟨v,i,b⟩
    cases b
    · have a := oa (v,i,true)
      change o (v,i,false) = !o (v,i,true) at a
      cases h : o (v,i,true) <;> simp [pick,h,a]
    · simp [pick]
  have pick_inj (v : Fin n) (b : Bool) : Function.Injective (fun i => pick v i b) := by
    intro a d h
    exact congrArg (fun x : Port n => x.2.1) h
  have count (v : Fin n) (b : Bool) :
      (univ.filter (fun x : Port n => o x = b ∧ x.1 = v)).card = 3 := by
    have eq : univ.filter (fun x : Port n => o x = b ∧ x.1 = v) =
        univ.image (fun i : Fin 3 => pick v i b) := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_image]
      constructor
      · rintro ⟨hs,hv⟩
        refine ⟨x.2.1,?_⟩
        rw [← hv,← hs,pick_unique]
      · rintro ⟨i,rfl⟩
        exact ⟨pick_sign v i b,rfl⟩
    rw [eq, card_image_of_injective _ (pick_inj v b)]
    simp
  have out_count (v : Fin n) : (U.filter (fun x => x.1 = v)).card = 3 := by
    rw [show U.filter (fun x => x.1 = v) = univ.filter (fun x : Port n => o x = true ∧ x.1 = v) by
      ext x; simp [U]]
    exact count v true
  have in_count (v : Fin n) : (U.filter (fun x => (B x).1 = v)).card = 3 := by
    have eq : (U.filter (fun x => (B x).1 = v)).image B =
        univ.filter (fun x : Port n => o x = false ∧ x.1 = v) := by
      ext x
      simp only [mem_image,mem_filter,mem_univ,true_and,memU]
      constructor
      · rintro ⟨y,⟨hy,hv⟩,rfl⟩
        exact ⟨by simp [ob,hy],hv⟩
      · rintro ⟨hx,hv⟩
        exact ⟨B x,⟨by simp [ob,hx],by rw [hb x,hv]⟩,hb x⟩
    rw [← card_image_of_injective _ B.injective, eq]
    exact count v false
  obtain ⟨d,db,ds⟩ := RegularFactors.color (fun x : Port n => x.1)
    (fun x => (B x).1) U 3 out_count in_count
  have out_exists (v : Fin n) (f : Fin 3) :
      ∃ x : Port n, x ∈ U ∧ x.1 = v ∧ d x = f.val := by
    let S := U.filter (fun x => x.1 = v)
    have cardS : S.card = 3 := out_count v
    have inj : Set.InjOn d S := by
      intro a ha b hb eq
      by_contra ne
      exact ds a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 ne
        (Or.inl ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)) eq
    have image : S.image d = range 3 := by
      apply eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        exact mem_range.mpr (db x (mem_filter.mp hx).1)
      · rw [card_image_of_injOn inj,cardS,card_range]
    have hf : f.val ∈ S.image d := by rw [image]; exact mem_range.mpr f.isLt
    obtain ⟨x,hx,hd⟩ := mem_image.mp hf
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,hd⟩
  choose e eu es ed using out_exists
  let q (f : Fin 3) (v : Fin n) := (B (e v f)).1
  have qinj (f : Fin 3) : Function.Injective (q f) := by
    intro v w eq
    have h : e v f = e w f := by
      by_contra ne
      exact ds _ (eu v f) _ (eu w f) ne (Or.inr eq) ((ed v f).trans (ed w f).symm)
    exact (es v f).symm.trans ((congrArg Prod.fst h).trans (es w f))
  let P (f : Fin 3) : Perm (Fin n) := Equiv.ofBijective (q f)
    ⟨qinj f,Finite.surjective_of_injective (qinj f)⟩
  let tail (x : Port n) := if o x then x else B x
  have tail_mem (x : Port n) : tail x ∈ U := by
    rw [memU]
    cases h : o x <;> simp [tail,h,ob]
  have same_tail (x : Port n) : tail (B x) = tail x := by
    cases h : o x <;> simp [tail,h,ob,hb x]
  let c (x : Port n) : Fin 3 := ⟨d (tail x),db _ (tail_mem x)⟩
  refine ⟨c,o,P,?_,?_,?_⟩
  · intro x
    exact ⟨Fin.ext (congrArg d (same_tail x)),ob x⟩
  · intro x hx
    have eq : e x.1 (c x) = x := by
      by_contra ne
      have dx : d x = (c x).val := by simp [c,tail,hx]
      exact ds _ (eu _ _) _ ((memU _).mpr hx) ne (Or.inl (es _ _))
        ((ed _ _).trans dx.symm)
    change (B x).1 = (B (e x.1 (c x))).1
    rw [eq]
  · intro x y same cc oo
    have dt : d (tail x) = d (tail y) := congrArg Fin.val cc
    have tt : tail x = tail y := by
      by_contra ne
      apply ds _ (tail_mem x) _ (tail_mem y) ne _ dt
      cases h : o x
      · have h' : o y = false := oo.symm.trans h
        exact Or.inr (by simp [tail,h,h',hb x,hb y,same])
      · have h' : o y = true := oo.symm.trans h
        exact Or.inl (by simp [tail,h,h',same])
    cases h : o x
    · have h' : o y = false := oo.symm.trans h
      exact B.injective (by simpa [tail,h,h'] using tt)
    · have h' : o y = true := oo.symm.trans h
      simpa [tail,h,h'] using tt

end PortFactors

-- Module PortLayout

namespace PortLayout
open Equiv
open PortFactors
variable {n : Nat}

set_option maxHeartbeats 1000000 in
/-- An arbitrary six-port matching (including dummy edges and loops) admits
a global ordered horizontal key and a signed vertical port at every end.
The slots at each vertex are one negative and one positive, then two negative and two positive. Opposite signs at different
vertices point toward one another in the natural vertex order. Only loops
have different keys at their ends (they represent contracted chains). -/
theorem layout (B : Perm (Port n)) (hb : Function.Involutive B) (hfb : ∀ x, B x ≠ x) :
    ∃ (c : Port n → Fin 3) (out sign : Port n → Bool) (xkey : Port n → Int),
    (∀ x, c (B x) = c x ∧ out (B x) = !out x) ∧
    (∀ x y, x.1 = y.1 → c x = c y → out x = out y → x = y) ∧
    (∀ x y, x.1 = y.1 → OrthSlot.group (c x) < OrthSlot.group (c y) → xkey x < xkey y) ∧
    (∀ x y, x.1 = y.1 → OrthSlot.group (c x) = OrthSlot.group (c y) →
      sign x = false → sign y = true → xkey x < xkey y) ∧
    (∀ x y, xkey x = xkey y → x = y ∨ x = B y) ∧
    (∀ x, x.1 ≠ (B x).1 → xkey x = xkey (B x)) ∧
    (∀ x, sign x = true → sign (B x) = false → x.1 ≤ (B x).1) ∧
    (∀ x y, x.1 = y.1 → c x = c y → out x ≠ out y → sign x ≠ sign y) := by
  classical
  obtain ⟨c,o,P,flip,step,ports⟩ := PortFactors.factors B hb hfb
  have hs : ∀ f : Fin 3, ∃ s : Fin n → Bool,
      ∀ x, s x = s (P f x) → s x = false ∧ P f x ≤ x := fun f => CycleSigns.signs (P f)
  choose s h using hs
  let sign (x : Port n) := OrthSlot.sign s (c x) x.1 (o x)
  let key (x : Port n) := OrthSlot.key P s (c x) x.1 (o x)
  let tail (x : Port n) := if o x then x else B x
  let code (x : Port n) : Int := 3*((tail x).1.val : Int)+(c x).val
  let X (x : Port n) : Int := 10*(n+1)*key x+code x
  have tail_out (x : Port n) : o (tail x) = true := by
    cases e : o x <;> simp [tail,e,(flip x).2]
  have tail_col (x : Port n) : c (tail x) = c x := by
    cases e : o x <;> simp [tail,e,(flip x).1]
  have tail_id (x : Port n) : tail (B x) = tail x := by
    cases e : o x <;> simp [tail,e,(flip x).2,hb x]
  have code_id (x : Port n) : code (B x) = code x := by simp [code,tail_id,(flip x).1]
  have code_bounds (x : Port n) : 0 ≤ code x ∧ code x < 3*(n:Int) := by
    have a := (tail x).1.isLt
    have b := (c x).isLt
    unfold code
    omega
  have code_unique {x y : Port n} (eq : code x = code y) : tail x = tail y := by
    have a := (c x).isLt
    have b := (c y).isLt
    have same : (tail x).1.val = (tail y).1.val ∧ (c x).val = (c y).val := by
      change 3*((tail x).1.val : Int)+(c x).val =
        3*((tail y).1.val : Int)+(c y).val at eq
      omega
    exact ports _ _ (Fin.ext same.1)
      ((tail_col x).trans ((Fin.ext same.2).trans (tail_col y).symm))
      ((tail_out x).trans (tail_out y).symm)
  have X_lt {x y : Port n} (lt : key x < key y) : X x < X y := by
    have a := code_bounds x
    have b := code_bounds y
    have p : 10*((n:Int)+1)*(key x+1) ≤ 10*((n:Int)+1)*key y :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    rw [mul_add,mul_one] at p
    change 10*((n:Int)+1)*key x+code x < 10*((n:Int)+1)*key y+code y
    omega
  have incoming (x : Port n) (hx : o x = false) :
      P (c x) (B x).1 = x.1 := by
    have h := step (B x) (by simp [(flip x).2,hx])
    rw [hb x,(flip x).1] at h
    exact h.symm
  refine ⟨c,o,sign,X,flip,ports,?_,?_,?_,?_,?_,?_⟩
  · intro x y v lt
    apply X_lt
    exact OrthSlot.group_lt P s _ _ _ _ _ _ lt
  · intro x y v same neg pos
    apply X_lt
    change OrthSlot.key P s (c x) x.1 (o x) < OrthSlot.key P s (c y) y.1 (o y)
    rw [← v]
    exact OrthSlot.order P s h _ _ _ _ _ neg (by simpa only [v] using pos) same
  · intro x y eq
    have e : key x = key y := by
      rcases lt_trichotomy (key x) (key y) with h|h|h
      · exact False.elim ((X_lt h).ne eq)
      · exact h
      · exact False.elim ((X_lt h).ne eq.symm)
    have ec : code x = code y := by
      change 10*((n:Int)+1)*key x+code x = 10*((n:Int)+1)*key y+code y at eq
      rw [e] at eq
      omega
    have t := code_unique ec
    cases hx : o x <;> cases hy : o y
    · exact Or.inl (B.injective (by simpa [tail,hx,hy] using t))
    · exact Or.inr (by
        have q : B x = y := by simpa [tail,hx,hy] using t
        rw [← q,hb x])
    · exact Or.inr (by simpa [tail,hx,hy] using t)
    · exact Or.inl (by simpa [tail,hx,hy] using t)
  · intro x ne
    have hx : key x = key (B x) := by
      cases e : o x
      · have q := incoming x e
        have ne' : P (c x) (B x).1 ≠ (B x).1 := by rwa [q]
        have k := OrthSlot.out_key P s (c x) (B x).1 ne'
        rw [q] at k
        simpa only [key,(flip x).1,(flip x).2,e,Bool.not_false] using k.symm
      · have q := step x e
        have neq : P (c x) x.1 ≠ x.1 := by rwa [← q,ne_comm]
        have k := OrthSlot.out_key P s (c x) x.1 neq
        rw [← q] at k
        simpa only [key,(flip x).1,(flip x).2,e,Bool.not_true] using k
    change 10*((n:Int)+1)*key x+code x = 10*((n:Int)+1)*key (B x)+code (B x)
    rw [hx,code_id]
  · intro x sp sn
    cases hx : o x
    · have q := incoming x hx
      have sp' : s (c x) x.1 = false := by simpa [sign,OrthSlot.sign,hx] using sp
      have sn' : s (c x) (B x).1 = false := by
        simpa [sign,OrthSlot.sign,(flip x).1,(flip x).2,hx] using sn
      have hh := (h (c x) (B x).1 (by rw [q,sn',sp'])).2
      rwa [q] at hh
    · have q := step x hx
      have sp' : s (c x) x.1 = true := by simpa [sign,OrthSlot.sign,hx] using sp
      have sn' : s (c x) (B x).1 = true := by
        simpa [sign,OrthSlot.sign,(flip x).1,(flip x).2,hx] using sn
      have hh := (h (c x) x.1 (by rw [← q,sp',sn'])).1
      rw [sp'] at hh
      contradiction
  · intro x y hv hc hn eq
    have q : s (c x) x.1 = s (c y) y.1 := by rw [hv,hc]
    cases hx : o x <;> cases hy : o y
    · exact hn (hx.trans hy.symm)
    · change OrthSlot.sign s (c x) x.1 (o x) = OrthSlot.sign s (c y) y.1 (o y) at eq
      simp only [OrthSlot.sign,hx,hy,if_false,if_true,q] at eq
      cases hs : s (c y) y.1 <;> simp [hs] at eq
    · change OrthSlot.sign s (c x) x.1 (o x) = OrthSlot.sign s (c y) y.1 (o y) at eq
      simp only [OrthSlot.sign,hx,hy,if_false,if_true,q] at eq
      cases hs : s (c y) y.1 <;> simp [hs] at eq
    · exact hn (hx.trans hy.symm)

end PortLayout

-- Module ContractChains

namespace ContractChains
open Equiv Equiv.Perm
variable {T : Type*} [Fintype T] [DecidableEq T]
variable (J M : Perm T) (hj : Function.Involutive J) (hm : Function.Involutive M)
variable (mf : ∀ x, M x ≠ x)

abbrev Ends (J : Perm T) := {x : T // J x = x}

include hj hm mf in
/-- Contract alternating paths between fixed points of J. M pairs all
half-edges; J pairs the two ports of each degree-two block and fixes the
remaining endpoints. The first-return matching on the endpoints is a
fixed-point-free involution, with a positive, precisely characterized path
length for each endpoint. Any disjoint pure cycles need not be contracted. -/
theorem contract : ∃ (B : Perm (Ends J)) (len : Ends J → Nat),
    Function.Involutive B ∧ (∀ x, B x ≠ x) ∧
    ∀ x, 0 < len x ∧ (B x : T) = ((J*M)^len x) x ∧
      (∀ k, 0 < k → k < len x → J (((J*M)^k) x) ≠ ((J*M)^k) x) ∧
      len (B x) = len x ∧
      (∀ k, k ≤ len x → ((J*M)^k) (B x : T) = J (((J*M)^(len x-k)) (x : T))) ∧
      ∀ y k l, k < len x → l < len y →
        ((J*M)^k) (x : T) = ((J*M)^l) (y : T) → x = y ∧ k = l := by
  classical
  let P := J*M
  have jinv : J⁻¹ = J := by
    ext x
    apply J.injective
    simp [hj x]
  have minv : M⁻¹ = M := by
    ext x
    apply M.injective
    simp [hm x]
  have conj : J * P * J⁻¹ = P⁻¹ := by
    simp [P,jinv,minv,← mul_assoc, show J*J=1 by ext x; exact hj x]
  have commute (k : Int) : J * P ^ k = P ^ (-k) * J := by
    have q := conj_zpow (a := J) (b := P) (i := k)
    rw [conj,inv_zpow,← zpow_neg] at q
    calc
      J * P ^ k = (J * P ^ k * J⁻¹) * J := by group
      _ = P ^ (-k) * J := by rw [q]
  have commute_apply (k : Int) (x : T) :
      J ((P ^ k) x) = (P ^ (-k)) (J x) :=
    congrFun (congrArg DFunLike.coe (commute k)) x
  have poss (x : Ends J) : ∃ k : Nat, 0 < k ∧ J ((P ^ k) x) = (P ^ k) x := by
    refine ⟨orderOf P,orderOf_pos P,?_⟩
    rw [pow_orderOf_eq_one,one_apply,x.property]
  let len (x : Ends J) := Nat.find (poss x)
  have hit (x : Ends J) : 0 < len x ∧ J ((P ^ len x) x) = (P ^ len x) x :=
    Nat.find_spec (poss x)
  let next (x : Ends J) : Ends J := ⟨(P ^ len x) x,(hit x).2⟩
  have interior (x : Ends J) (k : Nat) (pos : 0 < k) (lt : k < len x) :
      J ((P ^ k) x) ≠ (P ^ k) x := by
    intro eq
    have h := Nat.find_min' (poss x) ⟨pos,eq⟩
    change len x ≤ k at h
    omega
  have reversal (x : Ends J) (k : Nat) (le : k ≤ len x) :
      (P ^ k) (next x) = J ((P ^ (len x-k)) x) := by
    change (P ^ k) ((P ^ len x) x) = J ((P ^ (len x-k)) x)
    have end_eq : (P ^ (-(len x : Int))) (x : T) = (P ^ len x) x := by
      have q := commute_apply (len x : Int) (x : T)
      rw [x.property,zpow_natCast] at q
      exact q.symm.trans (hit x).2
    rw [← zpow_natCast P k,← end_eq,← mul_apply,← zpow_add,← zpow_natCast P (len x-k),
      commute_apply,x.property]
    congr 2
    omega
  have ret (x : Ends J) : (P ^ len x) (next x) = (x : T) := by
    rw [reversal x _ le_rfl,Nat.sub_self,pow_zero,one_apply,x.property]
  have len_le (x : Ends J) : len (next x) ≤ len x := by
    apply Nat.find_min'
    refine ⟨(hit x).1,?_⟩
    rw [ret,x.property]
  have len_eq (x : Ends J) : len (next x) = len x := by
    apply le_antisymm (len_le x)
    by_contra hh
    have lt : len (next x) < len x := by omega
    have hpos := (hit (next x)).1
    have rev := reversal x (len (next x)) (len_le x)
    have fix := (hit (next x)).2
    rw [rev,hj] at fix
    exact interior x (len x - len (next x)) (by omega) (by omega) fix.symm
  have inv : Function.Involutive next := by
    intro x
    apply Subtype.ext
    change (P ^ len (next x)) (next x) = x
    rw [len_eq,ret]
  have free (x : Ends J) : next x ≠ x := by
    intro eq
    have loop : (P ^ len x) (x : T) = (x : T) := congrArg Subtype.val eq
    have pos := (hit x).1
    let k := len x / 2
    have cases : len x = 2*k ∨ len x = 2*k+1 := by dsimp [k]; omega
    rcases cases with even|odd
    · have rev := reversal x k (by dsimp [k]; omega)
      rw [eq,show len x-k=k by omega] at rev
      exact interior x k (by omega) (by omega) rev.symm
    · let y : T := (P ^ k) x
      have rev := reversal x (k+1) (by omega)
      rw [eq,show len x-(k+1)=k by omega,pow_succ',mul_apply] at rev
      change P y = J y at rev
      have mfix : M y = y := J.injective rev
      exact mf y mfix
  have separate (x y : Ends J) (k l : Nat) (hk : k < len x) (hl : l < len y)
      (eq : (P^k) (x:T) = (P^l) (y:T)) : x = y ∧ k = l := by
    have aux (x y : Ends J) (k l : Nat) (hk : k < len x)
        (eq : (P^k) (x:T) = (P^l) (y:T)) (hkl : l ≤ k) : x = y ∧ k = l := by
      have e : (P^(k-l)) (x:T) = (y:T) := by
        apply (P^l).injective
        rw [← mul_apply,← pow_add,show l+(k-l)=k by omega,eq]
      have z : k-l=0 := by
        by_contra ne
        exact interior x (k-l) (by omega) (by omega) (by rw [e,y.property])
      refine ⟨Subtype.ext (by rwa [z,pow_zero,one_apply] at e),by omega⟩
    by_cases hkl : l ≤ k
    · exact aux x y k l hk eq hkl
    · obtain ⟨a,b⟩ := aux y x l k hl eq.symm (by omega)
      exact ⟨a.symm,b.symm⟩
  let B : Perm (Ends J) := ⟨next,next,inv,inv⟩
  exact ⟨B,len,inv,free,fun x => ⟨(hit x).1,rfl,interior x,len_eq x,reversal x,separate x⟩⟩

end ContractChains

-- Module ChainSigns

namespace ChainSigns
open Equiv Equiv.Perm ContractChains
variable {T : Type*} [Fintype T] [DecidableEq T]
variable (J M : Perm T) (hj : Function.Involutive J) (hm : Function.Involutive M)
variable (mf : ∀ x, M x ≠ x)

include hj hm mf in
/-- Extend an arbitrary assignment of signs to the compressed matching:
degree-two blocks take negative precisely on chains whose two ends are
negative, and positive otherwise. A pure cycle is positive. All original
edges between degree-two blocks have equal signs, and no positive terminal
is adjacent to a negative degree-two block. -/
theorem extend :
    ∃ (B : Perm (Ends J)) (len : Ends J → Nat), Function.Involutive B ∧
    (∀ x, B x ≠ x) ∧
    (∀ x, 0 < len x ∧ (B x : T) = ((J*M)^len x) (x : T)) ∧
    ∀ sig : Ends J → Bool, ∃ s : T → Bool,
      (∀ x : Ends J, s x = sig x) ∧
      (∀ x, J x ≠ x → s (J x) = s x) ∧
      (∀ x, J x ≠ x → J (M x) ≠ M x → s (M x) = s x) ∧
      (∀ x : Ends J, J (M x) ≠ M x → s x = true → s (M x) = true) ∧
      ∀ x : Ends J, J (M x) = M x → (B x : T) = M x := by
  classical
  obtain ⟨B,len,bi,bf,hall⟩ := ContractChains.contract J M hj hm mf
  let P := J*M
  have ret (x : Ends J) : (B x : T) = (P^len x) (x:T) := (hall x).2.1
  have pos (x : Ends J) : 0 < len x := (hall x).1
  have inside (x : Ends J) (k : Nat) (hk : 0 < k) (hl : k < len x) :
      J ((P^k) (x:T)) ≠ (P^k) (x:T) := (hall x).2.2.1 k hk hl
  have lens (x : Ends J) : len (B x) = len x := (hall x).2.2.2.1
  have rev (x : Ends J) (k : Nat) (hk : k ≤ len x) :
      (P^k) (B x:T) = J ((P^(len x-k)) (x:T)) := (hall x).2.2.2.2.1 k hk
  have sep (x y : Ends J) (k l : Nat) (hk : k < len x) (hl : l < len y)
      (e : (P^k) (x:T) = (P^l) (y:T)) : x = y ∧ k = l :=
    (hall x).2.2.2.2.2 y k l hk hl e
  have Papp (x : T) : P x = J (M x) := rfl
  have Mapp (x : T) : M x = J (P x) := by rw [Papp,hj]
  have direct (x : Ends J) (h : J (M x) = M x) : len x = 1 := by
    by_contra ne
    have hlt : 1 < len x := by have := pos x; omega
    have bad := inside x 1 (by decide) hlt
    rw [pow_one,Papp,h] at bad
    exact bad h
  refine ⟨B,len,bi,bf,fun x => ⟨pos x,ret x⟩,?_⟩
  intro sig
  let bad (z : T) := ∃ x : Ends J, ∃ k : Nat,
    0 < k ∧ k < len x ∧ (P^k) (x:T) = z ∧ sig x = false ∧ sig (B x) = false
  let s (z : T) : Bool := if h : J z = z then sig ⟨z,h⟩ else !decide (bad z)
  have badJ (z : T) : bad z → bad (J z) := by
    rintro ⟨x,k,kp,kl,e,sa,sb⟩
    refine ⟨B x,len x-k,by omega,by rw [lens]; omega,?_,sb,?_⟩
    · rw [rev x _ (by omega),show len x-(len x-k)=k by omega,e]
    · rw [bi x]
      exact sa
  have iffJ (z : T) : bad z ↔ bad (J z) :=
    ⟨badJ z,fun h => by have q := badJ (J z) h; rwa [hj] at q⟩
  have Mneg (z : T) (nz : J z ≠ z) (nm : J (M z) ≠ M z) : bad z → bad (M z) := by
    rintro ⟨x,k,kp,kl,e,sa,sb⟩
    have step : (P^(k+1)) (x:T) = J (M z) := by rw [pow_succ',mul_apply,e,Papp]
    have strict : k+1 < len x := by
      by_contra ne
      have eq : k+1 = len x := by omega
      rw [eq,← ret] at step
      have prop := (B x).property
      rw [step,hj] at prop
      exact nm prop.symm
    have h : bad (J (M z)) := ⟨x,k+1,by omega,strict,step,sa,sb⟩
    exact (iffJ (M z)).mpr h
  refine ⟨s,?_,?_,?_,?_,?_⟩
  · intro x
    simp [s,x.property]
  · intro x nx
    have nJ : J (J x) ≠ J x := fun h => nx ((hj x).symm.trans h).symm
    simp [s,nx,nJ,← iffJ x]
  · intro x nx nm
    have eq : bad (M x) ↔ bad x := ⟨fun h => by
      have m := Mneg (M x) nm (by simpa [hm x] using nx) h
      rwa [hm x] at m,Mneg x nx nm⟩
    simp [s,nx,nm,eq]
  · intro x nx hp
    have sx : sig x = true := by simpa [s,x.property] using hp
    by_contra neg
    have hbad : bad (M x) := by
      simp [s,nx] at neg
      exact neg
    obtain ⟨y,k,kp,kl,e,sy,sby⟩ := hbad
    have lt : 1 < len x := by
      by_contra hh
      have eq : len x = 1 := by have := pos x; omega
      have retx := ret x
      rw [eq,pow_one,Papp] at retx
      have prop := (B x).property
      rw [retx,hj] at prop
      exact nx prop.symm
    have q : (P^(len x-1)) (B x:T) = M x := by
      rw [rev x _ (by omega),show len x-(len x-1)=1 by omega,pow_one,Papp,hj]
    have eq := (sep y (B x) k (len x-1) kl (by rw [lens]; omega) (e.trans q.symm)).1
    rw [eq,bi x,sx] at sby
    contradiction
  · intro x h
    rw [ret,direct x h,pow_one,Papp,h]

end ChainSigns

-- Module K6Strong
namespace K6Strong
open OMA.S_e_topp46_3d_orth_2bend
set_option synthInstance.maxSize 12000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem complete_six_rays : ∃ (p : Fin 6 → Point) (c d : Fin 6 → Fin 6 → Point),
    (∀ u i, -15 ≤ p u i ∧ p u i ≤ 15) ∧
    (∀ u v i, -15 ≤ c u v i ∧ c u v i ≤ 15 ∧ -15 ≤ d u v i ∧ d u v i ≤ 15) ∧
    Drawing (⊤ : SimpleGraph (Fin 6)) p (fun u v => OrthStretch.triple (p u) (c u v) (d u v) (p v)) ∧
    (∀ u v, u < v → (⊤ : SimpleGraph (Fin 6)).Adj u v → ∃ i j k, Along (p u) (c u v) i ∧ Along (c u v) (d u v) j ∧ Along (d u v) (p v) k ∧ i ≠ j ∧ j ≠ k ∧ Disjoint (segment (p u) (c u v)) (segment (d u v) (p v))) ∧
    (p 5 0 < p 1 0 ∧ p 1 0 < p 4 0 ∧ p 4 0 < p 3 0 ∧ p 3 0 < p 0 0 ∧ p 0 0 < p 2 0) ∧
    ∀ (v : Fin 6) (z : Point), z 0 = p v 0 → z 1 = p v 1 →
      (if v < 3 then p v 2 ≤ z 2 else z 2 ≤ p v 2) →
      ∀ u w : Fin 6, u < w → z ∈ OrthStretch.triple (p u) (c u w) (d u w) (p w) → z = p v := by
  let p : Fin 6 → Point := ![![13, 7, 6], ![10, 3, 6], ![14, 2, 6], ![12, 4, 1], ![11, 6, 3], ![8, 3, 1]]
  let c : Fin 6 → Fin 6 → Point := ![
    ![![0, 0, 0], ![13, 15, 6], ![15, 7, 6], ![13, 4, 6], ![11, 7, 6], ![13, 7, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![10, 1, 6], ![10, 3, 1], ![11, 3, 6], ![2, 3, 6]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![14, 4, 6], ![11, 2, 6], ![14, 2, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![12, 6, 1], ![9, 4, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![8, 6, 3]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]
  let d : Fin 6 → Fin 6 → Point := ![
    ![![0, 0, 0], ![10, 15, 6], ![15, 2, 6], ![12, 4, 6], ![11, 7, 3], ![8, 7, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![14, 1, 6], ![12, 3, 1], ![11, 6, 6], ![2, 3, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![14, 4, 1], ![11, 2, 3], ![8, 2, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![12, 6, 3], ![9, 3, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![8, 3, 3]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]
  let ax : Fin 6 → Fin 6 → Fin 3 → Fin 3 := ![
    ![![0, 0, 0], ![1, 0, 1], ![0, 1, 0], ![1, 0, 2], ![0, 2, 1], ![2, 0, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![1, 0, 1], ![2, 0, 1], ![0, 1, 2], ![0, 2, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 2, 0], ![0, 2, 1], ![2, 0, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 2, 0], ![0, 1, 0]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 1, 2]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]
  let A (u v : Fin 6) : Fin 3 → Point := ![p u, c u v, d u v]
  let B (u v : Fin 6) : Fin 3 → Point := ![c u v, d u v, p v]
  let L (u v : Fin 6) (s i : Fin 3) := min (A u v s i) (B u v s i)
  let U (u v : Fin 6) (s i : Fin 3) := max (A u v s i) (B u v s i)
  let apart (u v : Fin 6) (s : Fin 3) (x y : Fin 6) (t : Fin 3) :=
    ∃ i : Fin 3, U u v s i < L x y t i ∨ U x y t i < L u v s i
  let meet (u v : Fin 6) (s : Fin 3) (x y : Fin 6) (t : Fin 3) (w : Fin 6) :=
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
  let link (u v : Fin 6) (s : Fin 3) := segment (A u v s) (B u v s)
  let r (u v : Fin 6) := link u v 0 ∪ link u v 1 ∪ link u v 2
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
  have rays : ∀ v u w : Fin 6, u < w → ∀ s : Fin 3,
      U u w s 0 < p v 0 ∨ p v 0 < L u w s 0 ∨
      U u w s 1 < p v 1 ∨ p v 1 < L u w s 1 ∨
      (if v < 3 then U u w s 2 ≤ p v 2 else p v 2 ≤ L u w s 2) := by decide +kernel
  have xorder : p 5 0 < p 1 0 ∧ p 1 0 < p 4 0 ∧ p 4 0 < p 3 0 ∧
      p 3 0 < p 0 0 ∧ p 0 0 < p 2 0 := by decide +kernel
  have drawing : Drawing (⊤ : SimpleGraph (Fin 6)) p r := by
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

  have axes : ∀ u v, u < v → (⊤ : SimpleGraph (Fin 6)).Adj u v → ∃ i j k,
      Along (p u) (c u v) i ∧ Along (c u v) (d u v) j ∧ Along (d u v) (p v) k ∧
      i ≠ j ∧ j ≠ k ∧ Disjoint (segment (p u) (c u v)) (segment (d u v) (p v)) := by
    intro u v uv _
    obtain ⟨h,n₁,n₂,dis⟩ := valid u v uv
    exact ⟨ax u v 0,ax u v 1,ax u v 2,h 0,h 1,h 2,n₁,n₂,Set.disjoint_left.mpr (fun _ => sep dis)⟩
  have pb : ∀ u i, -15 ≤ p u i ∧ p u i ≤ 15 := by decide +kernel
  have cb : ∀ u v i, -15 ≤ c u v i ∧ c u v i ≤ 15 ∧ -15 ≤ d u v i ∧ d u v i ≤ 15 := by decide +kernel
  refine ⟨p,c,d,pb,cb,drawing,axes,xorder,?_⟩
  intro v z hx hy hz u w huw h
  obtain ⟨s, hs⟩ := covered h
  rcases rays v u w huw s with ha|ha|ha|ha|ha
  · rw [← hx] at ha
    exact False.elim ((not_lt_of_ge (hs 0).2) ha)
  · rw [← hx] at ha
    exact False.elim ((not_lt_of_ge (hs 0).1) ha)
  · rw [← hy] at ha
    exact False.elim ((not_lt_of_ge (hs 1).2) ha)
  · rw [← hy] at ha
    exact False.elim ((not_lt_of_ge (hs 1).1) ha)
  · funext i
    fin_cases i
    · exact hx
    · exact hy
    · split_ifs at ha hz with hsign
      · exact le_antisymm ((hs 2).2.trans ha) hz
      · exact le_antisymm hz (ha.trans (hs 2).1)

end K6Strong

-- Module K7Strong

namespace K7Strong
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
      z 0 = p v 0 → z 1 = p v 1 → p v 2 ≤ z 2 →
      ∀ u w : Fin 7, u < w → missing.Adj u w → z ∈ OrthStretch.triple (p u) (c u w) (d u w) (p w) → z = p v := by
  let p : Fin 7 → Point := ![![2, 2, 2], ![3, 1, 3], ![3, 3, 1], ![1, 3, 3], ![4, 3, 5], ![5, 4, 3], ![3, 5, 4]]
  let c : Fin 7 → Fin 7 → Point := ![
    ![![0, 0, 0], ![2, 1, 2], ![2, 2, 1], ![1, 2, 2], ![4, 2, 2], ![2, 4, 2], ![2, 2, 4]],
    ![![0, 0, 0], ![0, 0, 0], ![3, 0, 3], ![0, 1, 3], ![3, 1, 5], ![6, 1, 3], ![3, 2, 3]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![3, 3, 0], ![3, 3, 2], ![5, 3, 1], ![3, 6, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 3, 6], ![2, 3, 3], ![1, 5, 3]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![5, 3, 5], ![4, 5, 5]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![5, 5, 3]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]
  let d : Fin 7 → Fin 7 → Point := ![
    ![![0, 0, 0], ![3, 1, 2], ![2, 3, 1], ![1, 2, 3], ![4, 2, 5], ![5, 4, 2], ![2, 5, 4]],
    ![![0, 0, 0], ![0, 0, 0], ![3, 0, 1], ![0, 3, 3], ![3, 3, 5], ![6, 4, 3], ![3, 2, 4]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 3, 0], ![4, 3, 2], ![5, 3, 3], ![3, 6, 4]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![4, 3, 6], ![2, 4, 3], ![3, 5, 3]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![5, 4, 5], ![3, 5, 5]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![5, 5, 4]],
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
      U u w s 1 < p v 1 ∨ p v 1 < L u w s 1 ∨ U u w s 2 ≤ p v 2 := by decide +kernel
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
    · exact le_antisymm ((hs 2).2.trans ha) hz

end K7Strong

-- Module K7Negative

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

end K7Negative

-- Module K7Complete

namespace K7Complete
open OMA.S_e_topp46_3d_orth_2bend

set_option synthInstance.maxSize 12000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem complete_seven : ∃ (p : Fin 7 → Point) (c d : Fin 7 → Fin 7 → Point),
    (∀ u i, -15 ≤ p u i ∧ p u i ≤ 15) ∧
    (∀ u v i, -15 ≤ c u v i ∧ c u v i ≤ 15 ∧ -15 ≤ d u v i ∧ d u v i ≤ 15) ∧
    Drawing (⊤ : SimpleGraph (Fin 7)) p (fun u v => OrthStretch.triple (p u) (c u v) (d u v) (p v)) ∧
    (∀ u v, u < v → (⊤ : SimpleGraph (Fin 7)).Adj u v → ∃ i j k, Along (p u) (c u v) i ∧ Along (c u v) (d u v) j ∧ Along (d u v) (p v) k ∧ i ≠ j ∧ j ≠ k ∧ Disjoint (segment (p u) (c u v)) (segment (d u v) (p v))) := by
  let p : Fin 7 → Point := ![![2, 2, 2], ![3, 1, 3], ![3, 3, 1], ![1, 3, 3], ![4, 3, 5], ![5, 4, 3], ![3, 5, 4]]
  let c : Fin 7 → Fin 7 → Point := ![
    ![![0, 0, 0], ![2, 1, 2], ![2, 2, 1], ![1, 2, 2], ![4, 2, 2], ![2, 4, 2], ![2, 2, 4]],
    ![![0, 0, 0], ![0, 0, 0], ![3, 0, 3], ![0, 1, 3], ![3, 1, 5], ![6, 1, 3], ![3, 2, 3]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![3, 3, 0], ![3, 3, 2], ![5, 3, 1], ![3, 6, 1]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 3, 6], ![2, 3, 3], ![1, 5, 3]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![5, 3, 5], ![4, 5, 5]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![5, 5, 3]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]
  let d : Fin 7 → Fin 7 → Point := ![
    ![![0, 0, 0], ![3, 1, 2], ![2, 3, 1], ![1, 2, 3], ![4, 2, 5], ![5, 4, 2], ![2, 5, 4]],
    ![![0, 0, 0], ![0, 0, 0], ![3, 0, 1], ![0, 3, 3], ![3, 3, 5], ![6, 4, 3], ![3, 2, 4]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 3, 0], ![4, 3, 2], ![5, 3, 3], ![3, 6, 4]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![4, 3, 6], ![2, 4, 3], ![3, 5, 3]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![5, 4, 5], ![3, 5, 5]],
    ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![5, 5, 4]],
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
  have drawing : Drawing (⊤ : SimpleGraph (Fin 7)) p r := by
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
  have axes : ∀ u v, u < v → (⊤ : SimpleGraph (Fin 7)).Adj u v → ∃ i j k,
      Along (p u) (c u v) i ∧ Along (c u v) (d u v) j ∧ Along (d u v) (p v) k ∧
      i ≠ j ∧ j ≠ k ∧ Disjoint (segment (p u) (c u v)) (segment (d u v) (p v)) := by
    intro u v uv _
    obtain ⟨h,n₁,n₂,dis⟩ := valid u v uv
    exact ⟨ax u v 0,ax u v 1,ax u v 2,h 0,h 1,h 2,n₁,n₂,Set.disjoint_left.mpr (fun _ => sep dis)⟩
  have pb : ∀ u i, -15 ≤ p u i ∧ p u i ≤ 15 := by decide +kernel
  have cb : ∀ u v i, -15 ≤ c u v i ∧ c u v i ≤ 15 ∧ -15 ≤ d u v i ∧ d u v i ≤ 15 := by decide +kernel
  exact ⟨p,c,d,pb,cb,drawing,axes⟩

end K7Complete

-- Module FitTemplate

namespace OrthFit
open OMA.S_e_topp46_3d_orth_2bend OrthStretch Finset
local notation "seg" => OMA.S_e_topp46_3d_orth_2bend.segment

/-- Fit finite terminal anchors, with nonshrinking gaps, by a strictly
increasing horizontal coordinate change. The only relevant template
coordinates are the finite terminal x values. -/
theorem anchors {k : Nat} (p : Fin k → Point) (S : Finset (Fin k)) (X : Fin k → Int)
    (inj : ∀ u ∈ S, ∀ v ∈ S, p u 0 = p v 0 → u = v)
    (order : ∀ u ∈ S, ∀ v ∈ S, p u 0 ≤ p v 0 → X u - p u 0 ≤ X v - p v 0) :
    ∃ f : Int → Int, StrictMono f ∧ ∀ u ∈ S, f (p u 0) = X u := by
  classical
  let A := S.image (fun v => p v 0)
  let tgt (x : Int) : Int := if h : ∃ v ∈ S, p v 0 = x then X h.choose else 0
  have at_anchor (u : Fin k) (hu : u ∈ S) : tgt (p u 0) = X u := by
    have h : ∃ v ∈ S, p v 0 = p u 0 := ⟨u,hu,rfl⟩
    simp only [tgt,dif_pos h]
    rw [inj _ h.choose_spec.1 u hu h.choose_spec.2]
  have ord : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → tgt a - a ≤ tgt b - b := by
    intro a ha b hb le
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    rw [at_anchor u hu,at_anchor v hv]
    exact order u hu v hv le
  obtain ⟨f,mono,hf⟩ := IntStretch.extend A tgt ord
  exact ⟨f,mono,fun u hu => (hf (p u 0) (mem_image.mpr ⟨u,hu,rfl⟩)).trans (at_anchor u hu)⟩

/-- If all anchor coordinates lie in [-15,15], spacing the desired
coordinates by 30 automatically suffices for the nonshrinking condition. -/
theorem spaced_anchors {k : Nat} (p : Fin k → Point) (S : Finset (Fin k)) (X : Fin k → Int)
    (bound : ∀ u ∈ S, -15 ≤ p u 0 ∧ p u 0 ≤ 15)
    (inj : ∀ u ∈ S, ∀ v ∈ S, p u 0 = p v 0 → u = v)
    (order : ∀ u ∈ S, ∀ v ∈ S, p u 0 < p v 0 → X u + 30 ≤ X v) :
    ∃ f : Int → Int, StrictMono f ∧ ∀ u ∈ S, f (p u 0) = X u := by
  apply anchors p S X inj
  intro u hu v hv le
  rcases lt_or_eq_of_le le with h|h
  · have a := bound u hu
    have b := bound v hv
    have q := order u hu v hv h
    omega
  · have eq := inj u hu v hv h
    subst v
    exact le_rfl

/-- Translation on y and z, and an arbitrary strict horizontal stretch. -/
def transform (f : Int → Int) (Y Z : Int) (i : Fin 3) : Int → Int :=
  if i = 0 then f else if i = 1 then (fun x => x+Y) else (fun x => x+Z)
lemma transform_mono (f : Int → Int) (Y Z : Int) (h : StrictMono f) :
    ∀ i, StrictMono (transform f Y Z i) := by
  intro i
  fin_cases i
  · simpa [transform] using h
  · intro a b ab
    simp [transform]
    omega
  · intro a b ab
    simp [transform]
    omega

/-- Fitted three-link templates lie inside their y band and z slab; every
specified signed ray remains clear over the entire integer lattice. -/
theorem fit {k : Nat} (G : SimpleGraph (Fin k)) (p : Fin k → Point)
    (c d : Fin k → Fin k → Point) (f : Int → Int) (Y Z : Int)
    (hf : StrictMono f)
    (pb : ∀ u i, -15 ≤ p u i ∧ p u i ≤ 15)
    (cb : ∀ u v i, -15 ≤ c u v i ∧ c u v i ≤ 15 ∧ -15 ≤ d u v i ∧ d u v i ≤ 15)
    (drawing : Drawing G p (fun u v => triple (p u) (c u v) (d u v) (p v)))
    (axes : ∀ u v, u < v → G.Adj u v → ∃ i j k,
      Along (p u) (c u v) i ∧ Along (c u v) (d u v) j ∧ Along (d u v) (p v) k ∧
      i ≠ j ∧ j ≠ k ∧ Disjoint (seg (p u) (c u v)) (seg (d u v) (p v)))
    (S : Finset (Fin k)) (up : Fin k → Bool)
    (ray : ∀ v ∈ S, ∀ z : Point, z 0 = p v 0 → z 1 = p v 1 →
      (if up v then p v 2 ≤ z 2 else z 2 ≤ p v 2) →
      ∀ u w, u < w → G.Adj u w → z ∈ triple (p u) (c u w) (d u w) (p w) → z = p v) :
    ∃ (q : Fin k → Point) (r : Fin k → Fin k → Set Point),
      Drawing G q r ∧ (∀ v, q v 0 = f (p v 0)) ∧
      (∀ v, Y-15 ≤ q v 1 ∧ q v 1 ≤ Y+15 ∧ Z-15 ≤ q v 2 ∧ q v 2 ≤ Z+15) ∧
      (∀ u v z, z ∈ r u v → Y-15 ≤ z 1 ∧ z 1 ≤ Y+15 ∧ Z-15 ≤ z 2 ∧ z 2 ≤ Z+15) ∧
      ∀ v ∈ S, ∀ z : Point, z 0 = q v 0 → z 1 = q v 1 →
      (if up v then q v 2 ≤ z 2 else z 2 ≤ q v 2) →
      ∀ u w, u < w → G.Adj u w → z ∈ r u w → z = q v := by
  let F := transform f Y Z
  have mono := transform_mono f Y Z hf
  let q := fun v => pt F (p v)
  let r := fun u v => triple (pt F (p u)) (pt F (c u v)) (pt F (d u v)) (pt F (p v))
  refine ⟨q,r,drawing_map F mono p c d drawing axes,?_,?_,?_,?_⟩
  · intro v
    simp [q,pt,F,transform]
  · intro v
    have h1 := pb v 1
    have h2 := pb v 2
    simp [q,pt,F,transform]
    omega
  · intro u v z hz
    have box {a b : Point} (a1 : -15 ≤ a 1 ∧ a 1 ≤ 15) (a2 : -15 ≤ a 2 ∧ a 2 ≤ 15)
        (b1 : -15 ≤ b 1 ∧ b 1 ≤ 15) (b2 : -15 ≤ b 2 ∧ b 2 ≤ 15)
        (hmem : z ∈ seg (pt F a) (pt F b)) :
        Y-15 ≤ z 1 ∧ z 1 ≤ Y+15 ∧ Z-15 ≤ z 2 ∧ z 2 ≤ Z+15 := by
      have aa := hmem 1
      have bb := hmem 2
      change min (a 1+Y) (b 1+Y) ≤ z 1 ∧ z 1 ≤ max (a 1+Y) (b 1+Y) at aa
      change min (a 2+Z) (b 2+Z) ≤ z 2 ∧ z 2 ≤ max (a 2+Z) (b 2+Z) at bb
      omega
    rcases hz with (h|h)|h
    · exact box (pb u 1) (pb u 2) ⟨(cb u v 1).1,(cb u v 1).2.1⟩
        ⟨(cb u v 2).1,(cb u v 2).2.1⟩ h
    · exact box ⟨(cb u v 1).1,(cb u v 1).2.1⟩ ⟨(cb u v 2).1,(cb u v 2).2.1⟩
        (cb u v 1).2.2 (cb u v 2).2.2 h
    · exact box (cb u v 1).2.2 (cb u v 2).2.2 (pb v 1) (pb v 2) h
  · intro v hv z hx hy hz u w uw adj mem
    exact triple_ray_map F mono (up v) (fun a ax ay az am => ray v hv a ax ay az u w uw adj am) hx hy hz mem

end OrthFit

-- Module FitGadgets

namespace FitGadgets
open OMA.S_e_topp46_3d_orth_2bend Finset OrthStretch

/-- A template after placement. Internal paths and vertices fit the stated
band and slab, and the designated terminal rays remain unobstructed. -/
def Placed {k : Nat} (G : SimpleGraph (Fin k)) (S : Finset (Fin k))
    (X : Fin k → Int) (Y Z : Int) (up : Fin k → Bool) : Prop :=
  ∃ (q : Fin k → Point) (r : Fin k → Fin k → Set Point),
    Drawing G q r ∧ (∀ v ∈ S, q v 0 = X v) ∧
    (∀ v, Y-15 ≤ q v 1 ∧ q v 1 ≤ Y+15 ∧ Z-15 ≤ q v 2 ∧ q v 2 ≤ Z+15) ∧
    (∀ u v z, z ∈ r u v → Y-15 ≤ z 1 ∧ z 1 ≤ Y+15 ∧ Z-15 ≤ z 2 ∧ z 2 ≤ Z+15) ∧
    ∀ v ∈ S, ∀ z : Point, z 0 = q v 0 → z 1 = q v 1 →
      (if up v then q v 2 ≤ z 2 else z 2 ≤ q v 2) →
      ∀ u w, u < w → G.Adj u w → z ∈ r u w → z = q v

def sixOrder (X : Fin 6 → Int) : Prop :=
  X 5 < X 1 ∧ X 1 < X 4 ∧ X 4 < X 3 ∧ X 3 < X 0 ∧ X 0 < X 2

lemma six_order_inj (X : Fin 6 → Int) (h : sixOrder X) : Function.Injective X := by
  intro u v e
  rcases h with ⟨h1,h2,h3,h4,h5⟩
  fin_cases u <;> fin_cases v <;> simp at * <;> omega

lemma six_order_same (X Y : Fin 6 → Int) (hX : sixOrder X) (hY : sixOrder Y) :
    ∀ u v, X u < X v → Y u < Y v := by
  intro u v h
  rcases hX with ⟨a,b,c,d,e⟩
  rcases hY with ⟨a',b',c',d',e'⟩
  fin_cases u <;> fin_cases v <;> simp at * <;> omega

theorem six (X : Fin 6 → Int) (Y Z : Int)
    (ord : sixOrder X) (gaps : ∀ u v, X u < X v → X u+30 ≤ X v) :
    Placed (⊤ : SimpleGraph (Fin 6)) univ X Y Z (fun v => decide (v < 3)) := by
  obtain ⟨p,c,d,pb,cb,drawing,axes,order,ray⟩ := K6Strong.complete_six_rays
  have po : sixOrder (fun v => p v 0) := order
  obtain ⟨f,hf,align⟩ := OrthFit.spaced_anchors p univ X (fun u _ => pb u 0)
    (fun u _ v _ eq => six_order_inj _ po eq) (fun u _ v _ lt => gaps u v (six_order_same _ _ po ord u v lt))
  have rr : ∀ v ∈ (univ : Finset (Fin 6)), ∀ z : Point, z 0 = p v 0 → z 1 = p v 1 →
      (if decide (v < 3) then p v 2 ≤ z 2 else z 2 ≤ p v 2) →
      ∀ u w, u < w → (⊤ : SimpleGraph (Fin 6)).Adj u w →
      z ∈ triple (p u) (c u w) (d u w) (p w) → z = p v := by
    intro v _ z hx hy hz u w uw _ mem
    exact ray v z hx hy (by simpa using hz) u w uw mem
  obtain ⟨q,r,dd,xx,bb,br,rc⟩ := OrthFit.fit (⊤ : SimpleGraph (Fin 6)) p c d f Y Z hf pb cb drawing axes univ _ rr
  exact ⟨q,r,dd,fun v hv => (xx v).trans (align v hv),bb,br,rc⟩

def sevenTerminals : Finset (Fin 7) := {3,4}
lemma mem_seven (v : Fin 7) : v ∈ sevenTerminals ↔ v = 3 ∨ v = 4 := by simp [sevenTerminals]

theorem seven (X : Fin 7 → Int) (Y Z : Int) (up : Bool)
    (gaps : X 3+30 ≤ X 4) : Placed K7Strong.missing sevenTerminals X Y Z (fun _ => up) := by
  have template : ∃ (p : Fin 7 → Point) (c d : Fin 7 → Fin 7 → Point),
    (∀ u i, -15 ≤ p u i ∧ p u i ≤ 15) ∧
    (∀ u v i, -15 ≤ c u v i ∧ c u v i ≤ 15 ∧ -15 ≤ d u v i ∧ d u v i ≤ 15) ∧
    Drawing K7Strong.missing p (fun u v => OrthStretch.triple (p u) (c u v) (d u v) (p v)) ∧
    (∀ u v, u < v → K7Strong.missing.Adj u v → ∃ i j k, Along (p u) (c u v) i ∧
      Along (c u v) (d u v) j ∧ Along (d u v) (p v) k ∧ i ≠ j ∧ j ≠ k ∧
      Disjoint (segment (p u) (c u v)) (segment (d u v) (p v))) ∧ p 3 0 < p 4 0 ∧
    ∀ v : Fin 7, v = 3 ∨ v = 4 → ∀ z : Point, z 0 = p v 0 → z 1 = p v 1 →
      (if up then p v 2 ≤ z 2 else z 2 ≤ p v 2) →
      ∀ u w, u < w → K7Strong.missing.Adj u w → z ∈ triple (p u) (c u w) (d u w) (p w) → z = p v := by
    cases up
    · exact K7Negative.two_terminal_rays
    · exact K7Strong.two_terminal_rays
  obtain ⟨p,c,d,pb,cb,drawing,axes,ord,ray⟩ := template
  have inj : ∀ u ∈ sevenTerminals, ∀ v ∈ sevenTerminals, p u 0 = p v 0 → u = v := by
    intro u hu v hv eq
    rcases (mem_seven u).mp hu with rfl|rfl <;> rcases (mem_seven v).mp hv with rfl|rfl
    all_goals first | rfl | omega
  have horder : ∀ u ∈ sevenTerminals, ∀ v ∈ sevenTerminals, p u 0 < p v 0 → X u+30 ≤ X v := by
    intro u hu v hv lt
    rcases (mem_seven u).mp hu with rfl|rfl <;> rcases (mem_seven v).mp hv with rfl|rfl <;> omega
  obtain ⟨f,hf,align⟩ := OrthFit.spaced_anchors p sevenTerminals X (fun u _ => pb u 0) inj horder
  obtain ⟨q,r,dd,xx,bb,br,rc⟩ := OrthFit.fit K7Strong.missing p c d f Y Z hf pb cb drawing axes sevenTerminals (fun _ => up)
    (fun v hv z hx hy hz => ray v ((mem_seven v).mp hv) z hx hy hz)
  exact ⟨q,r,dd,fun v hv => (xx v).trans (align v hv),bb,br,rc⟩

theorem complete (Y Z : Int) : Placed (⊤ : SimpleGraph (Fin 7)) ∅ (fun _ => 0) Y Z (fun _ => true) := by
  obtain ⟨p,c,d,pb,cb,drawing,axes⟩ := K7Complete.complete_seven
  obtain ⟨q,r,dd,xx,bb,br,rc⟩ := OrthFit.fit (⊤ : SimpleGraph (Fin 7)) p c d id Y Z strictMono_id pb cb drawing axes ∅ (fun _ => true)
    (fun _ hv => (notMem_empty _ hv).elim)
  exact ⟨q,r,dd,by simp,bb,br,rc⟩

end FitGadgets

-- Module Assemble

namespace OrthAssemble
open OMA.S_e_topp46_3d_orth_2bend
open OMA.R_e_topp46_3d_orth_2bend_R1
open OrthBlock
open Finset

def orderedPath {k : Nat} (r : Fin k → Fin k → Set Point) (u v : Fin k) : Set Point :=
  if u < v then r u v else r v u

lemma unoriented {k : Nat} {G : SimpleGraph (Fin k)} {p : Fin k → Point}
    {r : Fin k → Fin k → Set Point} (d : Drawing G p r) {u v : Fin k} (e : G.Adj u v) :
    Route (p u) (p v) (orderedPath r u v) ∧
    (∀ w, p w ∈ orderedPath r u v → w = u ∨ w = v) ∧
    ∀ s t, G.Adj s t → (u,v) ≠ (s,t) → (u,v) ≠ (t,s) →
      ∀ z, z ∈ orderedPath r u v → z ∈ orderedPath r s t →
      ∃ w, (w=u ∨ w=v) ∧ (w=s ∨ w=t) ∧ z=p w := by
  by_cases uv : u < v
  · have h := d.2 u v uv e
    simp only [orderedPath,uv,if_true]
    refine ⟨h.1,h.2.1,?_⟩
    intro s t adj ne ne' z a b
    by_cases st : s < t
    · exact h.2.2 s t st adj ne z a (by simpa [orderedPath,st] using b)
    · have ts : t < s := lt_of_le_of_ne (le_of_not_gt st) adj.ne.symm
      obtain ⟨w,hw,hw',eq⟩ := h.2.2 t s ts adj.symm ne' z a (by simpa [orderedPath,st] using b)
      exact ⟨w,hw,hw'.symm,eq⟩
  · have vu : v < u := lt_of_le_of_ne (le_of_not_gt uv) e.ne.symm
    have h := d.2 v u vu e.symm
    simp only [orderedPath,uv,if_false]
    refine ⟨route_rev h.1,fun w hw => (h.2.1 w hw).symm,?_⟩
    intro s t adj ne ne' z a b
    by_cases st : s < t
    · have neq : (v,u) ≠ (s,t) := by
        intro h
        exact ne' (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      obtain ⟨w,hw,hw',eq⟩ := h.2.2 s t st adj neq z a (by simpa [orderedPath,st] using b)
      exact ⟨w,hw.symm,hw',eq⟩
    · have ts : t < s := lt_of_le_of_ne (le_of_not_gt st) adj.ne.symm
      have neq : (v,u) ≠ (t,s) := by
        intro h
        exact ne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      obtain ⟨w,hw,hw',eq⟩ := h.2.2 t s ts adj.symm neq z a (by simpa [orderedPath,st] using b)
      exact ⟨w,hw.symm,hw'.symm,eq⟩

variable {n m : Nat} (G : SimpleGraph (Fin n)) (blk : Fin n → Fin m)
variable (k : Fin m → Nat) (lab : ∀ b, {v : Fin n // blk v = b} ≃ Fin (k b))
variable (shape : ∀ b, SimpleGraph (Fin (k b)))
variable (S : ∀ b, Finset (Fin (k b))) (X : ∀ b, Fin (k b) → Int)
variable (Y Z : Fin m → Int) (sgn : ∀ b, Fin (k b) → Bool)

def ix (v : Fin n) (b : Fin m) (h : blk v = b) : Fin (k b) := lab b ⟨v,h⟩

/-- Given a finite labeled block decomposition and compatible terminal keys,
assemble the entire graph. This statement separates all geometry from
the combinatorics that chooses the terminal labels, signs, and heights. -/
theorem assemble
    (placed : ∀ b, FitGadgets.Placed (shape b) (S b) (X b) (Y b) (Z b) (sgn b))
    (adj : ∀ u v, G.Adj u v → ∀ b (hu : blk u = b) (hv : blk v = b),
      (shape b).Adj (ix blk k lab u b hu) (ix blk k lab v b hv))
    (nonisolated : ∀ a, ∃ b, G.Adj a b ∧ blk a = blk b)
    (Ysep : ∀ b c, b ≠ c → ∀ y, Y b-15 ≤ y → y ≤ Y b+15 → Y c-15 ≤ y → y ≤ Y c+15 → False)
    (keys : ∀ u v, outEdge G blk u v →
      X (blk u) (ix blk k lab u (blk u) rfl) = X (blk v) (ix blk k lab v (blk v) rfl))
    (unique : ∀ u v s t, outEdge G blk u v → outEdge G blk s t → (u,v) ≠ (s,t) →
      X (blk u) (ix blk k lab u (blk u) rfl) ≠ X (blk s) (ix blk k lab s (blk s) rfl))
    (terminal : ∀ u v, outEdge G blk u v →
      ix blk k lab u (blk u) rfl ∈ S (blk u) ∧ ix blk k lab v (blk v) rfl ∈ S (blk v))
    (height : Fin n → Fin n → Int)
    (gap : ∀ u v, outEdge G blk u v → ∀ b, ¬ (Z b-15 ≤ height u v ∧ height u v ≤ Z b+15))
    (direction : ∀ u v, outEdge G blk u v → ∀ w, w = u ∨ w = v →
      if sgn (blk w) (ix blk k lab w (blk w) rfl) then Z (blk w)+15 < height u v
      else height u v < Z (blk w)-15) :
    ∃ p r, Drawing G p r := by
  classical
  choose q r d hx bounds pathbounds ray using placed
  let p (v : Fin n) := q (blk v) (ix blk k lab v (blk v) rfl)
  let ir (u v : Fin n) : Set Point := if eq : blk v = blk u then
    orderedPath (r (blk u)) (ix blk k lab u (blk u) rfl) (ix blk k lab v (blk u) eq) else ∅
  have peq (v : Fin n) (b : Fin m) (h : blk v = b) :
      p v = q b (ix blk k lab v b h) := by subst b; rfl
  have req (u v : Fin n) (b : Fin m) (hu : blk u = b) (hv : blk v = b) :
      ir u v = orderedPath (r b) (ix blk k lab u b hu) (ix blk k lab v b hv) := by
    subst b
    simp [ir,hv]
  have vY (v : Fin n) : inY (fun b => Y b-15) (fun b => Y b+15) (blk v) (p v 1) :=
    ⟨(bounds _ _).1,(bounds _ _).2.1⟩
  have vZ (v : Fin n) : inZ (fun b => Z b-15) (fun b => Z b+15) (blk v) (p v 2) :=
    (bounds _ _).2.2
  have iBoth (u v : Fin n) (eq : blk u = blk v) (z : Point) (hz : z ∈ ir u v) :
      Y (blk u)-15 ≤ z 1 ∧ z 1 ≤ Y (blk u)+15 ∧
      Z (blk u)-15 ≤ z 2 ∧ z 2 ≤ Z (blk u)+15 := by
    rw [req u v (blk u) rfl eq.symm] at hz
    unfold orderedPath at hz
    split at hz <;> exact pathbounds _ _ _ _ hz
  have index_eq (u v : Fin n) (b : Fin m) (hu : blk u = b) (hv : blk v = b)
      (eq : ix blk k lab u b hu = ix blk k lab v b hv) : u = v :=
    congrArg Subtype.val ((lab b).injective eq)
  have pinj : Function.Injective p := by
    intro u v e
    have eq : blk u = blk v := by
      by_contra ne
      exact Ysep _ _ ne _ (vY u).1 (vY u).2
        (by rw [e]; exact (vY v).1) (by rw [e]; exact (vY v).2)
    apply index_eq u v (blk u) rfl eq.symm
    exact (d (blk u)).1 (by rw [← peq u _ rfl,← peq v _ eq.symm,e])
  have intern : Drawing (inside G blk) p ir := by
    refine ⟨pinj,?_⟩
    intro u v uv e
    have b := e.2
    have lo := unoriented (d (blk u)) (adj u v e.1 (blk u) rfl b.symm)
    refine ⟨?_,?_,?_⟩
    · rw [req u v (blk u) rfl b.symm,peq u _ rfl,peq v _ b.symm]
      exact lo.1
    · intro w hw
      have wy := iBoth u v b (p w) hw
      have wb : blk w = blk u := by
        by_contra ne
        exact Ysep _ _ ne _ (vY w).1 (vY w).2 wy.1 wy.2.1
      rw [req u v (blk u) rfl b.symm,peq w _ wb] at hw
      exact (lo.2.1 _ hw).elim (fun h => Or.inl (index_eq w u _ wb rfl h))
        (fun h => Or.inr (index_eq w v _ wb b.symm h))
    · intro s t st f neq z a aa
      have sb : blk s = blk u := by
        by_contra ne
        have h1 := iBoth u v b z a
        have h2 := iBoth s t f.2 z aa
        exact Ysep _ _ ne _ h2.1 h2.2.1 h1.1 h1.2.1
      have tb : blk t = blk u := f.2.symm.trans sb
      have ne1 : (ix blk k lab u (blk u) rfl, ix blk k lab v (blk u) b.symm) ≠
          (ix blk k lab s (blk u) sb, ix blk k lab t (blk u) tb) := by
        intro h
        exact neq (Prod.ext (index_eq _ _ _ _ _ (congrArg Prod.fst h))
          (index_eq _ _ _ _ _ (congrArg Prod.snd h)))
      have ne2 : (ix blk k lab u (blk u) rfl, ix blk k lab v (blk u) b.symm) ≠
          (ix blk k lab t (blk u) tb, ix blk k lab s (blk u) sb) := by
        intro h
        have eq1 := index_eq u t _ _ _ (congrArg Prod.fst h)
        have eq2 := index_eq v s _ _ _ (congrArg Prod.snd h)
        omega
      rw [req u v (blk u) rfl b.symm] at a
      rw [req s t (blk u) sb tb] at aa
      obtain ⟨i,ia,ib,eq⟩ := lo.2.2 _ _ (adj s t f.1 _ sb tb) ne1 ne2 z a aa
      let w : Fin n := ((lab (blk u)).symm i).val
      have wb : blk w = blk u := ((lab (blk u)).symm i).property
      have wi : ix blk k lab w (blk u) wb = i := (lab (blk u)).apply_symm_apply i
      refine ⟨w,?_,?_,?_⟩
      · rw [← wi] at ia
        exact ia.elim (fun h => Or.inl (index_eq _ _ _ _ _ h)) (fun h => Or.inr (index_eq _ _ _ _ _ h))
      · rw [← wi] at ib
        exact ib.elim (fun h => Or.inl (index_eq _ _ _ _ _ h)) (fun h => Or.inr (index_eq _ _ _ _ _ h))
      · rwa [peq w _ wb,wi]
  have terminalRay (u v : Fin n) (he : outEdge G blk u v) (w : Fin n)
      (hw : w=u ∨ w=v) (z : Point) (hzm : z ∈ vert (p w) (height u v)) :
      z 0 = p w 0 ∧ z 1 = p w 1 ∧
      (if sgn (blk w) (ix blk k lab w (blk w) rfl) then p w 2 ≤ z 2 else z 2 ≤ p w 2) := by
    have a := vert_fixed _ _ _ hzm
    have h := hzm 2
    have dir := direction u v he w hw
    have zz := vZ w
    change min (p w 2) (onHeight (p w) (height u v) 2) ≤ z 2 ∧
      z 2 ≤ max (p w 2) (onHeight (p w) (height u v) 2) at h
    rw [onHeight_two] at h
    refine ⟨a.1,a.2,?_⟩
    change Z (blk w)-15 ≤ p w 2 ∧ p w 2 ≤ Z (blk w)+15 at zz
    split_ifs at dir ⊢ <;> omega
  have terminalMem (u v : Fin n) (he : outEdge G blk u v) (w : Fin n) (hw : w=u ∨ w=v) :
      ix blk k lab w (blk w) rfl ∈ S (blk w) := by
    rcases hw with hw|hw
    · rw [hw]
      exact (terminal u v he).1
    · rw [hw]
      exact (terminal u v he).2
  have ri (u v : Fin n) (he : outEdge G blk u v) (w : Fin n) (hw : w=u ∨ w=v)
      (s t : Fin n) (st : s<t) (es : G.Adj s t) (eq : blk s = blk t) (sw : blk s = blk w)
      (z : Point) (hz : z ∈ vert (p w) (height u v)) (hi : z ∈ ir s t) : z = p w := by
    have a := terminalRay u v he w hw z hz
    rw [req s t (blk w) sw (eq.symm.trans sw)] at hi
    unfold orderedPath at hi
    split at hi
    · exact ray _ _ (terminalMem u v he w hw) z a.1 a.2.1 a.2.2 _ _ ‹_› (adj s t es _ sw (eq.symm.trans sw)) hi
    · have revadj := adj t s es.symm (blk w) (eq.symm.trans sw) sw
      exact ray _ _ (terminalMem u v he w hw) z a.1 a.2.1 a.2.2 _ _
        (lt_of_le_of_ne (le_of_not_gt ‹¬ _ < _›) revadj.ne) revadj hi
  -- Vertex clearance follows from any incident edge in its local block.
  -- This is supplied separately below in the global theorem, since arbitrary local
  -- templates could otherwise have an isolated vertex on a ray.
  have vx (u v : Fin n) (he : outEdge G blk u v) (w : Fin n) (hw : w=u ∨ w=v)
      (a : Fin n) (same : blk a = blk w) (h : p a ∈ vert (p w) (height u v)) : a = w := by
    obtain ⟨b,ab,bb⟩ := nonisolated a
    have hpath (s t : Fin n) (st : s<t) (e : G.Adj s t) (eq : blk s = blk t)
        (sa : s=a ∨ t=a) (sw : blk s = blk w) : p a ∈ ir s t := by
      have route := (intern.2 s t st ⟨e,eq⟩).1
      rcases route with ⟨i,hi,hr⟩ | ⟨c,i,j,hi,hj,ij,hr⟩ | ⟨c,d,i,j,k,hi,hj,hk,ij,jk,dis,hr⟩
      all_goals rw [hr]
      all_goals rcases sa with rfl|rfl
      all_goals try simp only [Set.mem_union]
      all_goals first
        | exact fun _ => ⟨min_le_left _ _,le_max_left _ _⟩
        | exact fun _ => ⟨min_le_right _ _,le_max_right _ _⟩
        | exact Or.inl (fun _ => ⟨min_le_left _ _,le_max_left _ _⟩)
        | exact Or.inr (fun _ => ⟨min_le_right _ _,le_max_right _ _⟩)
        | exact Or.inl (Or.inl (fun _ => ⟨min_le_left _ _,le_max_left _ _⟩))
    apply pinj
    by_cases ht : a<b
    · exact ri u v he w hw a b ht ab bb same _ h (hpath a b ht ab bb (Or.inl rfl) same)
    · have bt : b<a := lt_of_le_of_ne (le_of_not_gt ht) ab.ne.symm
      exact ri u v he w hw b a bt ab.symm bb.symm (bb.symm.trans same) _ h
        (hpath b a bt ab.symm bb.symm (Or.inr rfl) (bb.symm.trans same))
  refine ⟨p,?_⟩
  exact glue G blk p ir (fun b => Y b-15) (fun b => Y b+15) (fun b => Z b-15) (fun b => Z b+15)
    height intern vY vZ (fun b c ne y a h => Ysep b c ne y a.1 a.2 h.1 h.2)
    (fun u v _ _ eq z h => ⟨(iBoth u v eq z h).1,(iBoth u v eq z h).2.1⟩)
    (fun u v _ _ eq z h => (iBoth u v eq z h).2.2)
    (fun u v he => by
      have h := terminal u v he
      exact (hx _ _ h.1).trans ((keys u v he).trans (hx _ _ h.2).symm))
    gap
    (fun u v s t he hs ne => by
      have h := terminal u v he
      have h' := terminal s t hs
      rw [show p u 0 = X (blk u) _ from hx _ _ h.1,show p s 0 = X (blk s) _ from hx _ _ h'.1]
      exact unique u v s t he hs ne)
    vx ri

end OrthAssemble

-- Module LabelBlocks

namespace OrthLabel
open Finset SimpleGraph OrthClique
inductive Kind where
| six | seven | missing
 deriving DecidableEq

def Kind.size : Kind → Nat
| .six => 6
| _ => 7

def Kind.shape : (k : Kind) → SimpleGraph (Fin k.size)
| .six => ⊤
| .seven => ⊤
| .missing => K7Strong.missing

def Kind.terminals : (k : Kind) → Finset (Fin k.size)
| .six => univ
| .seven => ∅
| .missing => ({3,4} : Finset (Fin 7))

variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

structure Local (S : Finset (Fin n)) where
  kind : Kind
  lab : {v : Fin n // v ∈ S} ≃ Fin kind.size
  adj : ∀ u v : {v : Fin n // v ∈ S}, G.Adj u.val v.val ↔ kind.shape.Adj (lab u) (lab v)
  terminal : ∀ u : {v : Fin n // v ∈ S}, ∀ w, w ∉ S → G.Adj u.val w → lab u ∈ kind.terminals

lemma complete_no_external (degree : G.maxDegree ≤ 6) {S : Finset (Fin n)}
    (card : S.card = 7)
    (complete : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    {v w : Fin n} (hv : v ∈ S) (hw : w ∉ S) (e : G.Adj v w) : False := by
  have hs : insert w (S.erase v) ⊆ G.neighborFinset v := by
    intro x hx
    rw [mem_neighborFinset]
    rcases mem_insert.mp hx with rfl|hx
    · exact e
    · exact complete v hv x (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
  have hd := card_le_card hs
  rw [card_neighborFinset_eq_degree,card_insert_of_notMem (fun h => hw (mem_erase.mp h).2)] at hd
  have he := card_erase_add_one hv
  have hmax := G.degree_le_maxDegree v
  omega

lemma label_pair {α : Type} (e : α ≃ Fin 7) {a b : α} (ne : a ≠ b) :
    ∃ f : α ≃ Fin 7, f a = 3 ∧ f b = 4 := by
  let f := e.trans (Equiv.swap (e a) 3)
  have fa : f a = 3 := by simp [f]
  have fb : f b ≠ 3 := fun eq => ne (f.injective (fa.trans eq.symm))
  let g := f.trans (Equiv.swap (f b) 4)
  refine ⟨g, ?_, ?_⟩
  · change Equiv.swap (f b) 4 (f a) = 3
    rw [fa]
    exact Equiv.swap_apply_of_ne_of_ne fb.symm (by decide)
  · simp [g]

theorem label_local (degree : G.maxDegree ≤ 6) {S : Finset (Fin n)} (h : Block G S) :
    Nonempty (Local G S) := by
  classical
  rcases h with h|⟨C,D,c,d,ne,me,rfl⟩
  · let e : {v : Fin n // v ∈ S} ≃ Fin 6 := Fintype.equivFinOfCardEq (by simpa using h.1)
    refine ⟨⟨Kind.six,e,?_,?_⟩⟩
    · intro u v
      change G.Adj u.val v.val ↔ e u ≠ e v
      exact ⟨fun hx eq => hx.ne (congrArg Subtype.val (e.injective eq)),
        fun hx => h.2 _ u.property _ v.property (fun eq => hx (congrArg e (Subtype.ext eq)))⟩
    · simp [Kind.terminals]
  · obtain ⟨a,b,ab,ha,hb,hcard,adj,closed⟩ := seven_structure G degree c d ne me
    have am : a ∈ C ∪ D := by
      have h' : a ∈ C \ D := by rw [ha]; simp
      exact mem_union_left D (mem_sdiff.mp h').1
    have bm : b ∈ C ∪ D := by
      have h' : b ∈ D \ C := by rw [hb]; simp
      exact mem_union_right C (mem_sdiff.mp h').1
    let e : {v : Fin n // v ∈ C ∪ D} ≃ Fin 7 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard)
    by_cases edge : G.Adj a b
    · have complete : ∀ x ∈ C ∪ D, ∀ y ∈ C ∪ D, x ≠ y → G.Adj x y := by
        intro x hx y hy neq
        by_cases exc : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
        · rcases exc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact edge
          · exact edge.symm
        · exact adj x hx y hy neq exc
      refine ⟨⟨Kind.seven,e,?_,?_⟩⟩
      · intro u v
        change G.Adj u.val v.val ↔ e u ≠ e v
        exact ⟨fun hx eq => hx.ne (congrArg Subtype.val (e.injective eq)),
          fun hx => complete _ u.property _ v.property (fun eq => hx (congrArg e (Subtype.ext eq)))⟩
      · intro u w hw ex
        exact (complete_no_external G degree hcard complete u.property hw ex).elim
    · let a' : {v : Fin n // v ∈ C ∪ D} := ⟨a,am⟩
      let b' : {v : Fin n // v ∈ C ∪ D} := ⟨b,bm⟩
      obtain ⟨f,fa,fb⟩ := label_pair e (show a' ≠ b' from fun h => ab (congrArg Subtype.val h))
      have ia (u : {v : Fin n // v ∈ C ∪ D}) : f u = 3 ↔ u.val = a := by
        rw [← fa,f.injective.eq_iff]; exact Subtype.ext_iff
      have ib (u : {v : Fin n // v ∈ C ∪ D}) : f u = 4 ↔ u.val = b := by
        rw [← fb,f.injective.eq_iff]; exact Subtype.ext_iff
      refine ⟨⟨Kind.missing,f,?_,?_⟩⟩
      · intro u v
        change G.Adj u.val v.val ↔ f u ≠ f v ∧ ¬ ((f u = 3 ∧ f v = 4) ∨ (f u = 4 ∧ f v = 3))
        rw [ia,ib,ia,ib]
        constructor
        · intro ex
          refine ⟨fun h => ex.ne (congrArg Subtype.val (f.injective h)),?_⟩
          rintro (⟨hu,hv⟩|⟨hu,hv⟩)
          · exact edge (hu ▸ hv ▸ ex)
          · exact edge (hv ▸ hu ▸ ex.symm)
        · rintro ⟨h,exc⟩
          exact adj _ u.property _ v.property (fun eq => h (congrArg f (Subtype.ext eq))) exc
      · intro u w hw ex
        change f u ∈ ({3,4} : Finset (Fin 7))
        simp only [mem_insert,mem_singleton,ia,ib]
        by_contra h
        push_neg at h
        exact hw (closed _ u.property h.1 h.2 _ ex)

structure Model where
  m : Nat
  blk : Fin n → Fin m
  kind : Fin m → Kind
  lab : ∀ b, {v : Fin n // blk v = b} ≃ Fin (kind b).size
  adj : ∀ b (u v : {v : Fin n // blk v = b}),
    G.Adj u.val v.val ↔ (kind b).shape.Adj (lab b u) (lab b v)
  terminal : ∀ u v, blk u ≠ blk v → G.Adj u v →
    lab (blk u) ⟨u,rfl⟩ ∈ (kind (blk u)).terminals
  nonisolated : ∀ u, ∃ v, G.Adj u v ∧ blk u = blk v
  external_unique : ∀ u v w, blk u ≠ blk v → blk u ≠ blk w → G.Adj u v → G.Adj u w → v = w

theorem label_model (degree : G.maxDegree ≤ 6)
    (cover : ∀ v, ∃ C, Six G C ∧ v ∈ C) : Nonempty (Model G) := by
  classical
  obtain ⟨old,closed,mem⟩ := partition G degree cover
  let B := univ.image old
  let m := B.card
  let e : {S : Finset (Fin n) // S ∈ B} ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
  let blk (v : Fin n) := e ⟨old v,mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩
  let S (b : Fin m) : Finset (Fin n) := (e.symm b).val
  have eqb (v : Fin n) : S (blk v) = old v := by simp [S,blk]
  have memS (v : Fin n) (b : Fin m) : v ∈ S b ↔ blk v = b := by
    obtain ⟨w,hw,he⟩ := mem_image.mp (e.symm b).property
    have hb : blk w = b := by
      apply e.symm.injective
      rw [show e.symm (blk w) = ⟨old w,mem_image.mpr ⟨w,mem_univ _,rfl⟩⟩ by simp [blk]]
      exact Subtype.ext he
    rw [← hb,eqb,mem]
    exact ⟨fun eq => e.injective.eq_iff.mpr (Subtype.ext eq),fun eq => by simpa only [eqb] using congrArg S eq⟩
  have hblock (b : Fin m) : Block G (S b) := by
    obtain ⟨v,hv,eq⟩ := mem_image.mp (e.symm b).property
    rw [← show old v = S b from eq]
    exact (closed v).1.1
  let L (b : Fin m) : Local G (S b) := Classical.choice (label_local G degree (hblock b))
  let E (b : Fin m) : {v : Fin n // blk v = b} ≃ {v : Fin n // v ∈ S b} :=
    Equiv.subtypeEquivRight (fun v => (memS v b).symm)
  let lab (b : Fin m) := (E b).trans (L b).lab
  refine ⟨⟨m,blk,fun b => (L b).kind,lab,?_,?_,?_,?_⟩⟩
  · intro b u v
    exact (L b).adj (E b u) (E b v)
  · intro u v ne ex
    exact (L (blk u)).terminal (E (blk u) ⟨u,rfl⟩) v
      (fun h => ne ((memS v (blk u)).mp h).symm) ex
  · intro u
    obtain ⟨C,hC,hu,hsub⟩ := block_cover G (hblock (blk u)) ((memS u (blk u)).mpr rfl)
    have hcard := hC.1
    have hc := card_erase_add_one hu
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (C.erase u).card by omega)
    exact ⟨v,hC.2 _ hu _ (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm,
      ((memS v (blk u)).mp (hsub (mem_erase.mp hv).2)).symm⟩
  · intro u v w hv hw ev ew
    exact OrthClique.external_unique G degree (hblock (blk u)) ((memS u (blk u)).mpr rfl)
      (fun h => hv ((memS v (blk u)).mp h).symm) (fun h => hw ((memS w (blk u)).mp h).symm) ev ew

end OrthLabel

-- Module RelabelSlots

namespace OrthRelabel
open OrthSlot

theorem six (X : Fin 6 → Int) (sgn : Fin 6 → Bool) (color : Fin 6 → Fin 3)
    (out : Fin 6 → Bool) (injX : Function.Injective X)
    (inj : Function.Injective (fun v => (color v,out v)))
    (opposite : ∀ u v, color u = color v → out u ≠ out v → sgn u ≠ sgn v)
    (groupOrder : ∀ u v, group (color u) < group (color v) → X u < X v)
    (signOrder : ∀ u v, group (color u) = group (color v) →
      sgn u = false → sgn v = true → X u < X v) :
    ∃ e : Equiv.Perm (Fin 6), FitGadgets.sixOrder (X ∘ e) ∧
      ∀ v, sgn (e v) = decide (v < 3) := by
  classical
  let p : Fin 6 ≃ Fin 3 × Bool := Equiv.ofBijective (fun v => (color v,out v))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by decide⟩)
  have col (f : Fin 3) (b : Bool) : color (p.symm (f,b)) = f :=
    congrArg Prod.fst (p.apply_symm_apply (f,b))
  have ou (f : Fin 3) (b : Bool) : out (p.symm (f,b)) = b :=
    congrArg Prod.snd (p.apply_symm_apply (f,b))
  have slots (f : Fin 3) : ∃ u v, color u = f ∧ color v = f ∧ sgn u = false ∧ sgn v = true := by
    let a := p.symm (f,false)
    let b := p.symm (f,true)
    have ne : sgn a ≠ sgn b := opposite a b ((col f false).trans (col f true).symm)
      (by change out (p.symm (f,false)) ≠ out (p.symm (f,true)); rw [ou,ou]; decide)
    cases ha : sgn a <;> cases hb : sgn b
    · exact (ne (ha.trans hb.symm)).elim
    · exact ⟨a,b,col f false,col f true,ha,hb⟩
    · exact ⟨b,a,col f true,col f false,hb,ha⟩
    · exact (ne (ha.trans hb.symm)).elim
  choose N P hN hP sN sP using slots
  let nl := if X (N 1) < X (N 2) then N 1 else N 2
  let nh := if X (N 1) < X (N 2) then N 2 else N 1
  let pl := if X (P 1) < X (P 2) then P 1 else P 2
  let ph := if X (P 1) < X (P 2) then P 2 else P 1
  have nlt : X nl < X nh := by
    dsimp [nl,nh]
    split_ifs with h
    · exact h
    · apply lt_of_le_of_ne (le_of_not_gt h)
      intro eq
      have hc := congrArg color (injX eq)
      rw [hN,hN] at hc
      exact (by decide : (2 : Fin 3) ≠ 1) hc
  have plt : X pl < X ph := by
    dsimp [pl,ph]
    split_ifs with h
    · exact h
    · apply lt_of_le_of_ne (le_of_not_gt h)
      intro eq
      have hc := congrArg color (injX eq)
      rw [hP,hP] at hc
      exact (by decide : (2 : Fin 3) ≠ 1) hc
  have gn0 : group (color (N 0)) = 0 := by rw [hN]; rfl
  have gp0 : group (color (P 0)) = 0 := by rw [hP]; rfl
  have gnl : group (color nl) = 1 := by
    dsimp [nl]; split <;> rw [hN] <;> rfl
  have gnh : group (color nh) = 1 := by
    dsimp [nh]; split <;> rw [hN] <;> rfl
  have gpl : group (color pl) = 1 := by
    dsimp [pl]; split <;> rw [hP] <;> rfl
  have gph : group (color ph) = 1 := by
    dsimp [ph]; split <;> rw [hP] <;> rfl
  have snl : sgn nl = false := by dsimp [nl]; split <;> exact sN _
  have snh : sgn nh = false := by dsimp [nh]; split <;> exact sN _
  have spl : sgn pl = true := by dsimp [pl]; split <;> exact sP _
  have sph : sgn ph = true := by dsimp [ph]; split <;> exact sP _
  have a : X (N 0) < X (P 0) := signOrder _ _ (gn0.trans gp0.symm) (sN _) (sP _)
  have b : X (P 0) < X nl := groupOrder _ _ (by rw [gp0,gnl]; decide)
  have c : X nh < X pl := signOrder _ _ (gnh.trans gpl.symm) snh spl
  let f : Fin 6 → Fin 6 := ![pl,P 0,ph,nh,nl,N 0]
  have ord : FitGadgets.sixOrder (X ∘ f) := ⟨a,b,nlt,c,plt⟩
  have fi : Function.Injective f := fun u v h =>
    FitGadgets.six_order_inj _ ord (congrArg X h)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fi,rfl⟩)
  refine ⟨e,ord,?_⟩
  intro v
  fin_cases v
  · exact spl
  · exact sP 0
  · exact sph
  · exact snh
  · exact snl
  · exact sN 0

theorem seven (X : Fin 7 → Int) (ne : X 3 ≠ X 4) :
    ∃ e : Equiv.Perm (Fin 7), X (e 3) < X (e 4) ∧
      (∀ u v, K7Strong.missing.Adj (e u) (e v) ↔ K7Strong.missing.Adj u v) ∧
      (∀ v, (e v = 3 ∨ e v = 4) ↔ v = 3 ∨ v = 4) := by
  by_cases h : X 3 < X 4
  · exact ⟨Equiv.refl _,h,fun _ _ => Iff.rfl,fun _ => Iff.rfl⟩
  · let e := Equiv.swap (3 : Fin 7) 4
    have es : e 3 = 4 ∧ e 4 = 3 := by decide
    refine ⟨e,?_,?_,?_⟩
    · rw [es.1,es.2]
      exact lt_of_le_of_ne (le_of_not_gt h) ne.symm
    · simp only [K7Strong.missing]
      decide +kernel
    · decide +kernel

end OrthRelabel

-- Module Wiring

namespace OrthWiring
open Equiv ContractChains PortFactors
abbrev Ports (n m : Nat) := Port n ⊕ (Fin m × Bool)
variable {n m : Nat}
def block : Ports n m → Fin n ⊕ Fin m
  | .inl x => .inl x.1
  | .inr x => .inr x.1

/-- Complete a partial interblock matching by duplicating all ports; an
unmatched original port is paired with its duplicate. Degree-two blocks
have two ports, six-clique blocks six. -/
def complete (M : Perm (Ports n m)) (hm : Function.Involutive M) :
    Perm (Ports n m × Bool) :=
  let F := fun x : Ports n m × Bool => if M x.1 = x.1 then (x.1,!x.2) else (M x.1,x.2)
  have inv : Function.Involutive F := by
    rintro ⟨x,b⟩
    by_cases eq : M x = x
    · simp [F,eq]
    · have ne : M (M x) ≠ M x := by rw [hm x]; exact Ne.symm eq
      simp [F,eq,Ne.symm eq,hm x]
  ⟨F,F,inv,inv⟩

lemma complete_inv (M : Perm (Ports n m)) (hm : Function.Involutive M) :
    Function.Involutive (complete M hm) := (complete M hm).left_inv
lemma complete_free (M : Perm (Ports n m)) (hm : Function.Involutive M) (x : Ports n m × Bool) :
    complete M hm x ≠ x := by
  rcases x with ⟨x,b⟩
  by_cases h : M x = x <;> cases b <;> simp [complete,h]
lemma complete_apply (M : Perm (Ports n m)) (hm : Function.Involutive M)
    (x : Ports n m) (b : Bool) (h : M x ≠ x) :
    complete M hm (x,b) = (M x,b) := by simp [complete,h]

/-- Local pairing fixes all K6 ports and swaps the two K7-e ports. -/
def J : Perm (Ports n m × Bool) :=
  let f : Ports n m × Bool → Ports n m × Bool := fun x =>
    (match x.1 with | .inl a => .inl a | .inr a => .inr (a.1,!a.2), x.2)
  have inv : Function.Involutive f := by
    rintro ⟨x,b⟩
    cases x with
    | inl x => rfl
    | inr x => rcases x with ⟨v,s⟩; cases s <;> rfl
  ⟨f,f,inv,inv⟩

lemma Jinv : Function.Involutive (J (n:=n) (m:=m)) := J.left_inv
lemma Jleft (a : Port n) (b : Bool) : J ((Sum.inl a : Ports n m),b) = (.inl a,b) := by rfl
lemma Jright (a : Fin m) (t b : Bool) :
    J ((Sum.inr (a,t) : Ports n m),b) = (.inr (a,!t),b) := by rfl
lemma Jright_ne (a : Fin m) (t b : Bool) :
    J ((Sum.inr (a,t) : Ports n m),b) ≠ (.inr (a,t),b) := by cases t <;> simp [J]

set_option maxHeartbeats 2000000 in
/-- Wire an arbitrary partial matching of clique ports. The output is
entirely combinatorial: signed terminal keys, a six-slot factor assignment,
and vertical block order. No drawing hypothesized. -/
theorem wire (M : Perm (Ports n m)) (hm : Function.Involutive M)
    (external : ∀ x, M x ≠ x → block (M x) ≠ block x) :
    ∃ (X : Ports n m → Int) (sign : Ports n m → Bool)
      (c : Port n → Fin 3) (out : Port n → Bool)
      (level : Fin n ⊕ Fin m → Nat),
      Function.Injective level ∧
      (∀ x, X (M x) = X x) ∧
      (∀ x y, X x = X y → x = y ∨ x = M y) ∧
      (∀ x y, X x < X y → X x+30 ≤ X y) ∧
      (∀ x y : Port n, x.1 = y.1 → c x = c y → out x = out y → x = y) ∧
      (∀ x y : Port n, x.1 = y.1 → OrthSlot.group (c x) < OrthSlot.group (c y) → X (.inl x) < X (.inl y)) ∧
      (∀ x y : Port n, x.1 = y.1 → OrthSlot.group (c x) = OrthSlot.group (c y) →
        sign (.inl x) = false → sign (.inl y)=true → X (.inl x) < X (.inl y)) ∧
      (∀ x y : Port n, x.1 = y.1 → c x = c y → out x ≠ out y → sign (.inl x) ≠ sign (.inl y)) ∧
      (∀ v, sign (.inr (v,true)) = sign (.inr (v,false))) ∧
      (∀ x, M x ≠ x → sign x = true → sign (M x) = false → level (block x) < level (block (M x))) := by
  classical
  let D := Ports n m × Bool
  let A : Perm D := J
  let C : Perm D := complete M hm
  obtain ⟨B,len,bi,bf,ret,extsign⟩ := ChainSigns.extend A C Jinv (complete_inv M hm) (complete_free M hm)
  let N := Fintype.card (Fin n × Bool)
  let e : Fin n × Bool ≃ Fin N := Fintype.equivFin _
  let endMap (a : Port N) : Ends A :=
    ⟨(.inl ((e.symm a.1).1,a.2), (e.symm a.1).2), rfl⟩
  have einj : Function.Injective endMap := by
    intro a b eq
    have h := congrArg Subtype.val eq
    have h1 := congrArg (fun x : D => x.2) h
    have h2 := congrArg (fun x : D => x.1) h
    change Sum.inl ((e.symm a.1).1,a.2) = Sum.inl ((e.symm b.1).1,b.2) at h2
    have h2 := Sum.inl.inj h2
    have h3 : e.symm a.1 = e.symm b.1 := Prod.ext (congrArg (fun x : Port n => x.1) h2) h1
    exact Prod.ext (e.symm.injective h3) (congrArg (fun x : Port n => x.2) h2)
  have esurj : Function.Surjective endMap := by
    rintro ⟨⟨a,b⟩,h⟩
    cases a with
    | inl a =>
      refine ⟨(e (a.1,b),a.2),?_⟩
      apply Subtype.ext
      simp [endMap]
    | inr a =>
      exact False.elim (Jright_ne a.1 a.2 b h)
  let E : Port N ≃ Ends A := Equiv.ofBijective endMap ⟨einj,esurj⟩
  let Q : Perm (Port N) := E.trans (B.trans E.symm)
  have qi : Function.Involutive Q := by
    intro x
    simp [Q,bi (E x)]
  have qf (x : Port N) : Q x ≠ x := by
    intro h
    exact bf (E x) (by have eq := congrArg E h; simpa [Q] using eq)
  obtain ⟨c,out,sg,key,flip,uniq,grp,ord,keyuniq,keyeq,face,opposite⟩ := PortLayout.layout Q qi qf
  let sig (x : Ends A) := sg (E.symm x)
  obtain ⟨s,sterm,sJ,sC,snear,direct⟩ := extsign sig
  let portOf (x : Port n) (b : Bool) : Port N := (e (x.1,b),x.2)
  have E_port (x : Port n) (b : Bool) : (E (portOf x b) : D) = (.inl x,b)  := by
    change (endMap (portOf x b) : D) = _
    simp [endMap,portOf]
  have s_port (x : Port n) (b : Bool) : s (.inl x,b) = sg (portOf x b) := by
    have h := sterm (E (portOf x b))
    change s (E (portOf x b) : D) = sg (E.symm (E (portOf x b))) at h
    simpa [E_port] using h
  have directQ (x y : Port N) (h : C (E x) = (E y : D)) : Q x = y := by
    have hfix : A (C (E x)) = C (E x) := by rw [h]; exact (E y).property
    apply E.injective
    apply Subtype.ext
    have qe : E (Q x) = B (E x) := by simp [Q]
    rw [qe,direct (E x) hfix,h]
  have directDiff (x y : Port N) (h : C (E x) = (E y : D)) : x.1 ≠ y.1 := by
    obtain ⟨i,a⟩ := x
    obtain ⟨j,b⟩ := y
    intro eq
    change i = j at eq
    subst j
    let v := (e.symm i).1
    let copy := (e.symm i).2
    change C (.inl (v,a),copy) = (.inl (v,b),copy) at h
    by_cases hM : M (.inl (v,a)) = .inl (v,a)
    · have h' := congrArg Prod.snd h
      have hh : C (.inl (v,a),copy) = (.inl (v,a),!copy) := by simp [C,complete,hM]
      rw [hh] at h'
      change (!copy) = copy at h'
      cases hc : copy <;> simp [hc] at h'
    · have eq' := congrArg Prod.fst (show C (.inl (v,a),copy) = (.inl (v,b),copy) from h)
      rw [show C (.inl (v,a),copy) = (M (.inl (v,a)),copy) from complete_apply M hm _ _ hM] at eq'
      change M (.inl (v,a)) = .inl (v,b) at eq'
      have ex := external _ hM
      rw [eq'] at ex
      exact ex rfl
  let nominal (x : D) : Int := if h : A x = x then key (E.symm ⟨x,h⟩)
    else if h : A (C x) = C x then key (E.symm ⟨C x,h⟩) else 0
  have nominal_end (x : Port N) : nominal (E x) = key x := by simp [nominal,(E x).property]
  have nominal_eq (x : D) : nominal (C x) = nominal x := by
    have ci : C (C x) = x := complete_inv M hm x
    by_cases a : A x = x <;> by_cases b : A (C x) = C x
    · let u := E.symm ⟨x,a⟩
      let v := E.symm ⟨C x,b⟩
      have h : C (E u) = (E v : D) := by simp [u,v]
      have q := directQ u v h
      have ne := directDiff u v h
      have k := keyeq u (by rwa [q])
      rw [q] at k
      simpa [nominal,a,b,u,v] using k.symm
    · simp [nominal,a,b,ci]
    · simp [nominal,a,b,ci]
    · simp [nominal,a,b,ci]
  let idx : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let id (x : D) : Int := min ((idx x).val : Int) ((idx (C x)).val : Int)
  have id_eq (x : D) : id (C x) = id x := by
    have ci : C (C x) = x := complete_inv M hm x
    simp only [id,ci,min_comm]
  have id_bound (x : D) : 0 ≤ id x ∧ id x < Fintype.card D := by
    have a := (idx x).isLt
    have b := (idx (C x)).isLt
    unfold id
    omega
  have id_inj {x y : D} (h : id x = id y) : x=y ∨ x=C y := by
    unfold id at h
    have ci := complete_inv M hm
    rcases min_choice ((idx x).val : Int) ((idx (C x)).val : Int) with a|a <;>
      rcases min_choice ((idx y).val : Int) ((idx (C y)).val : Int) with b|b
    all_goals rw [a,b] at h
    all_goals have h' := idx.injective (Fin.ext (Int.ofNat.inj h))
    · exact Or.inl h'
    · exact Or.inr h'
    · exact Or.inr (by rw [← h',ci])
    · exact Or.inl (C.injective h')
  let code (x : D) : Int := (Fintype.card D+1)*nominal x+id x
  have code_eq (x : D) : code (C x) = code x := by simp [code,nominal_eq,id_eq]
  have code_lt {x y : D} (h : nominal x < nominal y) : code x < code y := by
    have a := id_bound x
    have b := id_bound y
    have q : ((Fintype.card D : Int)+1)*(nominal x+1) ≤
        ((Fintype.card D : Int)+1)*nominal y := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    rw [mul_add,mul_one] at q
    change ((Fintype.card D : Int)+1)*nominal x+id x < ((Fintype.card D : Int)+1)*nominal y+id y
    omega
  have code_inj {x y : D} (h : code x = code y) : x=y ∨ x=C y := by
    rcases lt_trichotomy (nominal x) (nominal y) with a|a|a
    · exact False.elim ((code_lt a).ne h)
    · apply id_inj
      change ((Fintype.card D : Int)+1)*nominal x+id x = ((Fintype.card D : Int)+1)*nominal y+id y at h
      rw [a] at h
      omega
    · exact False.elim ((code_lt a).ne h.symm)
  let X (x : Ports n m) := 30*code (x,false)
  let sign (x : Ports n m) := s (x,false)
  let level : Fin n ⊕ Fin m → Nat := fun v =>
    match v with
    | .inl a => m+(e (a,false)).val
    | .inr b => b.val
  have lev_inj : Function.Injective level := by
    intro a b eq
    cases a <;> cases b
    · congr 1
      exact congrArg Prod.fst (e.injective (Fin.ext (Nat.add_left_cancel eq)))
    · rename_i x y
      have hy := y.isLt
      change m+(e (x,false)).val = y.val at eq
      omega
    · rename_i x y
      have hx := x.isLt
      change x.val = m+(e (y,false)).val at eq
      omega
    · congr 1
      exact Fin.ext eq
  refine ⟨X,sign,fun x => c (portOf x false), fun x => out (portOf x false),level,lev_inj,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    by_cases h : M x = x
    · rw [h]
    · have q := code_eq (x,false)
      change code (C (x,false)) = code (x,false) at q
      rw [complete_apply M hm x false h] at q
      change 30*code (M x,false) = 30*code (x,false)
      rw [q]
  · intro x y h
    have q : code (x,false) = code (y,false) := by change 30*code (x,false) = 30*code (y,false) at h; omega
    rcases code_inj q with a|a
    · exact Or.inl (congrArg Prod.fst a)
    · by_cases hy : M y = y
      · exact Or.inl (by have b := congrArg Prod.fst a; simpa [C,complete,hy] using b)
      · exact Or.inr (by rw [show C (y,false) = (M y,false) from complete_apply M hm y false hy] at a; exact congrArg Prod.fst a)
  · intro x y h
    change 30*code (x,false) < 30*code (y,false) at h
    change 30*code (x,false)+30 ≤ 30*code (y,false)
    omega
  · intro x y v cc oo
    have hv : (portOf x false).1 = (portOf y false).1 := by simp [portOf,v]
    exact Prod.ext v (congrArg (fun x : Port N => x.2) (uniq _ _ hv cc oo))
  · intro x y v h
    have hv : (portOf x false).1 = (portOf y false).1 := by simp [portOf,v]
    have q := grp _ _ hv h
    apply mul_lt_mul_of_pos_left _ (by decide : (0:Int)<30)
    apply code_lt
    rw [← E_port x false,← E_port y false,nominal_end,nominal_end]
    exact q
  · intro x y v h nx py
    have hv : (portOf x false).1 = (portOf y false).1 := by simp [portOf,v]
    have q := ord _ _ hv h (by simpa [sign,s_port] using nx) (by simpa [sign,s_port] using py)
    apply mul_lt_mul_of_pos_left _ (by decide : (0:Int)<30)
    apply code_lt
    rw [← E_port x false,← E_port y false,nominal_end,nominal_end]
    exact q
  · intro x y v cc oo
    have hv : (portOf x false).1 = (portOf y false).1 := by simp [portOf,v]
    simpa [sign,s_port] using opposite _ _ hv cc oo
  · intro v
    have q := sJ (Sum.inr (v,false),false) (Jright_ne v false false)
    change s (Sum.inr (v,true),false) = s (Sum.inr (v,false),false) at q
    exact q
  · intro x hx pos neg
    have stepC : C (x,false) = (M x,false) := complete_apply M hm x false hx
    generalize hmval : M x = y at *
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have q : C (E (portOf x false)) = (E (portOf y false) : D) := by rw [E_port,E_port,stepC]
        have dq := directQ _ _ q
        have df := directDiff _ _ q
        have h1 : sg (portOf x false) = true := by simpa [sign,s_port] using pos
        have h2 : sg (Q (portOf x false)) = false := by simpa [dq,sign,s_port] using neg
        have le := face _ h1 h2
        rw [dq] at le
        have lt := lt_of_le_of_ne le df
        change m+(e (x.1,false)).val < m+(e (y.1,false)).val
        exact Nat.add_lt_add_left lt m
      | inr y =>
        have q := snear (E (portOf x false)) (by rw [E_port,stepC]; exact Jright_ne y.1 y.2 false)
          (by rwa [E_port] )
        rw [E_port,stepC] at q
        exact False.elim (Bool.noConfusion (neg.symm.trans q))
    | inr x =>
      cases y with
      | inl y =>
        change x.1.val < m+(e (y.1,false)).val
        have t := x.1.isLt
        omega
      | inr y =>
        have q := sC (Sum.inr x,false) (Jright_ne x.1 x.2 false)
          (by rw [stepC]; exact Jright_ne y.1 y.2 false)
        rw [stepC] at q
        exact False.elim (Bool.noConfusion (neg.symm.trans (q.trans pos)))

end OrthWiring

-- Module PortModel

namespace OrthPortModel
open OrthLabel OrthWiring PortFactors Equiv Finset
variable {n : Nat} {G : SimpleGraph (Fin n)}

def isTerminal (L : Model G) (v : Fin n) : Prop :=
  L.lab (L.blk v) ⟨v,rfl⟩ ∈ (L.kind (L.blk v)).terminals

abbrev Term (L : Model G) := {v : Fin n // isTerminal L v}
abbrev Six (L : Model G) := {b : Fin L.m // L.kind b = Kind.six}
abbrev Near (L : Model G) := {b : Fin L.m // L.kind b = Kind.missing}

noncomputable def sixIx : Fin 3 × Bool ≃ Fin 6 :=
  Fintype.equivFinOfCardEq (by simp)
noncomputable def nearIx : Bool ≃ {i : Fin 7 // i ∈ Kind.missing.terminals} where
  toFun t := ⟨if t then 4 else 3,by
    cases t
    · change (3 : Fin 7) ∈ ({3,4} : Finset (Fin 7))
      exact mem_insert_self _ _
    · change (4 : Fin 7) ∈ ({3,4} : Finset (Fin 7))
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr rfl))⟩
  invFun x := decide (x.val = 4)
  left_inv := by intro b; cases b <;> rfl
  right_inv := by
    intro ⟨i,hi⟩
    change i ∈ ({3,4} : Finset (Fin 7)) at hi
    have h : i = 3 ∨ i=4 := by simpa only [mem_insert,mem_singleton] using hi
    rcases h with rfl|rfl <;> rfl

noncomputable def labSix (L : Model G) (b : Six L) :
    {v : Fin n // L.blk v = b.val} ≃ Fin 6 :=
  (L.lab b).trans (finCongr (congrArg Kind.size b.property))
noncomputable def labNear (L : Model G) (b : Near L) :
    {v : Fin n // L.blk v = b.val} ≃ Fin 7 :=
  (L.lab b).trans (finCongr (congrArg Kind.size b.property))

lemma term_at (L : Model G) {v : Fin n} {b : Fin L.m} (h : L.blk v = b) :
    isTerminal L v ↔ L.lab b ⟨v,h⟩ ∈ (L.kind b).terminals := by subst b; rfl

lemma six_all (k : Kind) (h : k = Kind.six) (i : Fin k.size) : i ∈ k.terminals := by
  subst k
  exact mem_univ _
lemma seven_none (k : Kind) (h : k = Kind.seven) (i : Fin k.size) : i ∉ k.terminals := by
  subst k
  exact notMem_empty i
lemma near_mem (k : Kind) (h : k = Kind.missing) (i : Fin k.size) :
    i ∈ k.terminals ↔ finCongr (congrArg Kind.size h) i ∈ Kind.missing.terminals := by
  subst k
  rfl

lemma six_term (L : Model G) (b : Six L) (v : {v : Fin n // L.blk v = b.val}) :
    isTerminal L v.val := by
  rw [term_at L v.property]
  exact six_all _ b.property _

lemma near_term (L : Model G) (b : Near L) (v : {v : Fin n // L.blk v = b.val}) :
    isTerminal L v.val ↔ labNear L b v ∈ Kind.missing.terminals := by
  rw [term_at L v.property]
  exact near_mem _ b.property _
noncomputable def sixCount (L : Model G) := Fintype.card (Six L)
noncomputable def nearCount (L : Model G) := Fintype.card (Near L)
noncomputable def sixEq (L : Model G) : Six L ≃ Fin (sixCount L) := Fintype.equivFin _
noncomputable def nearEq (L : Model G) : Near L ≃ Fin (nearCount L) := Fintype.equivFin _

noncomputable def blockMap (L : Model G) : Fin (sixCount L) ⊕ Fin (nearCount L) → Fin L.m
  | .inl b => ((sixEq L).symm b).val
  | .inr b => ((nearEq L).symm b).val

lemma blockMap_inj (L : Model G) : Function.Injective (blockMap L) := by
  intro x y eq
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      congr 1
      exact (sixEq L).symm.injective (Subtype.ext eq)
    | inr b =>
      have ha := ((sixEq L).symm a).property
      have hb := ((nearEq L).symm b).property
      change ((sixEq L).symm a).val = ((nearEq L).symm b).val at eq
      rw [eq,hb] at ha
      contradiction
  | inr a =>
    cases y with
    | inl b =>
      have ha := ((nearEq L).symm a).property
      have hb := ((sixEq L).symm b).property
      change ((nearEq L).symm a).val = ((sixEq L).symm b).val at eq
      rw [eq,hb] at ha
      contradiction
    | inr b =>
      congr 1
      exact (nearEq L).symm.injective (Subtype.ext eq)

noncomputable def ver (L : Model G) : Ports (sixCount L) (nearCount L) → Term L
  | .inl x =>
      let b := (sixEq L).symm x.1
      let v := (labSix L b).symm (sixIx x.2)
      ⟨v.val,six_term L b v⟩
  | .inr x =>
      let b := (nearEq L).symm x.1
      let v := (labNear L b).symm (nearIx x.2).val
      ⟨v.val,(near_term L b v).mpr (by simp [v]; exact (nearIx x.2).property)⟩

lemma ver_block (L : Model G) (x : Ports (sixCount L) (nearCount L)) :
    L.blk (ver L x).val = blockMap L (block x) := by
  cases x with
  | inl a => exact ((labSix L ((sixEq L).symm a.1)).symm (sixIx a.2)).property
  | inr a => exact ((labNear L ((nearEq L).symm a.1)).symm (nearIx a.2).val).property

lemma six_var (L : Model G) (b : Six L) (i : Fin 6) :
    (ver L (.inl (sixEq L b,sixIx.symm i))).val = ((labSix L b).symm i).val := by
  change ((labSix L ((sixEq L).symm (sixEq L b))).symm (sixIx (sixIx.symm i))).val = _
  rw [(sixEq L).symm_apply_apply b,sixIx.apply_symm_apply i]
lemma near_var (L : Model G) (b : Near L) (i : {i : Fin 7 // i ∈ Kind.missing.terminals}) :
    (ver L (.inr (nearEq L b,nearIx.symm i))).val = ((labNear L b).symm i.val).val := by
  change ((labNear L ((nearEq L).symm (nearEq L b))).symm (nearIx (nearIx.symm i)).val).val = _
  rw [(nearEq L).symm_apply_apply b,nearIx.apply_symm_apply i]

lemma ver_inj (L : Model G) : Function.Injective (ver L) := by
  intro x y eq
  have beq : block x = block y := blockMap_inj L (by rw [← ver_block L x,← ver_block L y,eq])
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have h : x.1 = y.1 := Sum.inl.inj beq
      rcases x with ⟨b,i⟩
      rcases y with ⟨b',j⟩
      change b=b' at h
      subst b'
      have q := congrArg Subtype.val eq
      change ((labSix L ((sixEq L).symm b)).symm (sixIx i)).val =
        ((labSix L ((sixEq L).symm b)).symm (sixIx j)).val at q
      have ee := sixIx.injective ((labSix L ((sixEq L).symm b)).symm.injective (Subtype.ext q))
      subst j
      rfl
    | inr y => contradiction
  | inr x =>
    cases y with
    | inl y => contradiction
    | inr y =>
      have h : x.1 = y.1 := Sum.inr.inj beq
      rcases x with ⟨b,i⟩
      rcases y with ⟨b',j⟩
      change b=b' at h
      subst b'
      have q := congrArg Subtype.val eq
      change ((labNear L ((nearEq L).symm b)).symm (nearIx i).val).val =
        ((labNear L ((nearEq L).symm b)).symm (nearIx j).val).val at q
      have ee := nearIx.injective (Subtype.ext ((labNear L ((nearEq L).symm b)).symm.injective (Subtype.ext q)))
      subst j
      rfl

lemma ver_surj (L : Model G) : Function.Surjective (ver L) := by
  intro v
  generalize h : L.kind (L.blk v.val) = k
  cases k
  · let b : Six L := ⟨L.blk v.val,h⟩
    let i := labSix L b ⟨v.val,rfl⟩
    refine ⟨.inl (sixEq L b,sixIx.symm i),Subtype.ext ?_⟩
    rw [six_var]
    simp [i]
  · exact False.elim (seven_none _ h _ ((term_at L rfl).mp v.property))
  · let b : Near L := ⟨L.blk v.val,h⟩
    let i : {i : Fin 7 // i ∈ Kind.missing.terminals} :=
      ⟨labNear L b ⟨v.val,rfl⟩,(near_term L b ⟨v.val,rfl⟩).mp v.property⟩
    refine ⟨.inr (nearEq L b,nearIx.symm i),Subtype.ext ?_⟩
    rw [near_var]
    simp [i]

noncomputable def portEq (L : Model G) : Ports (sixCount L) (nearCount L) ≃ Term L :=
  Equiv.ofBijective (ver L) ⟨ver_inj L,ver_surj L⟩

def externalAdj (L : Model G) (x y : Ports (sixCount L) (nearCount L)) : Prop :=
  G.Adj (ver L x).val (ver L y).val ∧ block x ≠ block y

lemma ext_unique (L : Model G) {x y z : Ports (sixCount L) (nearCount L)}
    (a : externalAdj L x y) (b : externalAdj L x z) : y = z := by
  apply ver_inj L
  apply Subtype.ext
  apply L.external_unique (ver L x).val
  · rw [ver_block,ver_block]
    exact fun h => a.2 (blockMap_inj L h)
  · rw [ver_block,ver_block]
    exact fun h => b.2 (blockMap_inj L h)
  · exact a.1
  · exact b.1

/-- A partial matching relation of maximum degree one is an involution
with fixed points exactly the vertices with no partner. -/
theorem make_matching {T : Type*} (R : T → T → Prop)
    (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    (unique : ∀ x y z, R x y → R x z → y=z) :
    ∃ M : Equiv.Perm T, Function.Involutive M ∧
    (∀ x y, R x y → M x = y) ∧ ∀ x, M x≠x → R x (M x) := by
  classical
  let f (x : T) := if h : ∃ y, R x y then h.choose else x
  have pair (x y : T) (h : R x y) : f x = y := by
    have e : ∃ y, R x y := ⟨y,h⟩
    simp only [f,dif_pos e]
    exact unique _ _ _ e.choose_spec h
  have rel (x : T) (h : f x ≠ x) : R x (f x) := by
    by_cases e : ∃ y, R x y
    · simp only [f,dif_pos e]
      exact e.choose_spec
    · exact False.elim (h (by simp [f,e]))
  have inv : Function.Involutive f := by
    intro x
    by_cases eq : f x = x
    · rw [eq,eq]
    · exact pair _ _ (sym _ _ (rel _ eq))
  exact ⟨⟨f,f,inv,inv⟩,inv,pair,rel⟩

theorem matching (L : Model G) : ∃ M : Equiv.Perm (Ports (sixCount L) (nearCount L)),
    Function.Involutive M ∧ (∀ x y, externalAdj L x y → M x = y) ∧
    ∀ x, M x ≠ x → block (M x) ≠ block x := by
  obtain ⟨M,inv,pair,rel⟩ := make_matching (externalAdj L)
    (fun x y h => ⟨h.1.symm,h.2.symm⟩) (fun x h => h.2 rfl) (fun _ _ _ => ext_unique L)
  exact ⟨M,inv,pair,fun x h => (rel x h).2.symm⟩

end OrthPortModel

-- Module ModelLayout

namespace ModelLayout
open OrthLabel OrthPortModel OrthWiring PortFactors FitGadgets OrthAssemble
open OMA.S_e_topp46_3d_orth_2bend
open Finset
variable {n : Nat} {G : SimpleGraph (Fin n)} (L : Model G)

abbrev P := Ports (sixCount L) (nearCount L)
noncomputable def vx (X : P L → Int) (v : Fin n) : Int := by
  classical
  exact if h : isTerminal L v then X ((portEq L).symm ⟨v,h⟩) else 0
noncomputable def vs (s : P L → Bool) (v : Fin n) : Bool := by
  classical
  exact if h : isTerminal L v then s ((portEq L).symm ⟨v,h⟩) else false

lemma vx_port (X : P L → Int) (p : P L) : vx L X (ver L p).val = X p := by
  have h := (ver L p).property
  simp only [vx,dif_pos h]
  change X ((portEq L).symm (portEq L p)) = X p
  rw [Equiv.symm_apply_apply]

lemma vs_port (s : P L → Bool) (p : P L) : vs L s (ver L p).val = s p := by
  have h := (ver L p).property
  simp only [vs,dif_pos h]
  change s ((portEq L).symm (portEq L p)) = s p
  rw [Equiv.symm_apply_apply]

/-- Placed templates only inspect the key and sign at terminal slots. -/
lemma placed_congr {k : Nat} {H : SimpleGraph (Fin k)} {S : Finset (Fin k)}
    {X X' : Fin k → Int} {Y Z : Int} {s s' : Fin k → Bool}
    (h : Placed H S X Y Z s)
    (ex : ∀ i ∈ S, X i = X' i) (es : ∀ i ∈ S, s i = s' i) :
    Placed H S X' Y Z s' := by
  obtain ⟨q,r,d,hx,b,p,ray⟩ := h
  refine ⟨q,r,d,fun i hi => (hx i hi).trans (ex i hi),b,p,?_⟩
  intro v hv z hx hy hz
  exact ray v hv z hx hy (by rwa [es v hv])

/-- The only remaining local relabelings are permutations of the six-clique
or the swap of the two missing-edge terminals. -/
structure Plan (b : Fin L.m) (kind : Kind) (X : Fin n → Int) (sg : Fin n → Bool) (Y Z : Int) where
  lab : {v : Fin n // L.blk v = b} ≃ Fin kind.size
  adj : ∀ u v, G.Adj u.val v.val → kind.shape.Adj (lab u) (lab v)
  term : ∀ v w, L.blk v = b → L.blk w ≠ b → G.Adj v w →
    ∀ hv : L.blk v = b, lab ⟨v,hv⟩ ∈ kind.terminals
  fitted : Placed kind.shape kind.terminals (fun i => X (lab.symm i).val) Y Z (fun i => sg (lab.symm i).val)

variable (M : Equiv.Perm (P L)) (external : ∀ x, M x ≠ x → block (M x) ≠ block x)
variable (X : P L → Int) (s : P L → Bool) (c : Port (sixCount L) → Fin 3) (out : Port (sixCount L) → Bool)
variable (uniq : ∀ x y, X x = X y → x = y ∨ x = M y)
variable (spacing : ∀ x y, X x < X y → X x+30 ≤ X y)
variable (slots : ∀ x y : Port (sixCount L), x.1 = y.1 → c x = c y → out x = out y → x = y)
variable (grp : ∀ x y : Port (sixCount L), x.1 = y.1 → OrthSlot.group (c x) < OrthSlot.group (c y) → X (.inl x) < X (.inl y))
variable (ord : ∀ x y : Port (sixCount L), x.1 = y.1 → OrthSlot.group (c x) = OrthSlot.group (c y) →
        s (.inl x) = false → s (.inl y)=true → X (.inl x) < X (.inl y))
variable (opp : ∀ x y : Port (sixCount L), x.1 = y.1 → c x = c y → out x ≠ out y → s (.inl x) ≠ s (.inl y))
variable (near_sign : ∀ v, s (.inr (v,true)) = s (.inr (v,false)))

include external uniq in
lemma within_inj {x y : P L} (same : block x = block y) (eq : X x = X y) : x=y := by
  rcases uniq x y eq with a|a
  · exact a
  · by_contra ne
    have h : M y ≠ y := a ▸ ne
    exact external y h (a.symm ▸ same)

include external uniq spacing slots grp ord opp in
theorem sixPlan (b : Six L) (Y Z : Int) :
    Nonempty (Plan L b.val Kind.six (vx L X) (vs L s) Y Z) := by
  classical
  let port (i : Fin 6) : Port (sixCount L) := (sixEq L b,sixIx.symm i)
  let Xi (i : Fin 6) := X (.inl (port i))
  let Si (i : Fin 6) := s (.inl (port i))
  let Ci (i : Fin 6) := c (port i)
  let Oi (i : Fin 6) := out (port i)
  have pi : Function.Injective port := by
    intro i j h
    exact sixIx.symm.injective (congrArg Prod.snd h)
  have xi : Function.Injective Xi := by
    intro i j h
    apply pi
    exact Sum.inl.inj (within_inj L M external X uniq (show block (.inl (port i)) = block (.inl (port j)) from rfl) h)
  have cs : Function.Injective (fun i => (Ci i,Oi i)) := by
    intro i j h
    exact pi (slots _ _ rfl (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨e,eo,es⟩ := OrthRelabel.six Xi Si Ci Oi xi cs
    (fun u v a d => opp _ _ rfl a d) (fun u v h => grp _ _ rfl h) (fun u v a d g => ord _ _ rfl a d g)
  let lab := (labSix L b).trans e.symm
  have xx (i : Fin 6) : vx L X (lab.symm i).val = Xi (e i) := by
    change vx L X ((labSix L b).symm (e i)).val = Xi (e i)
    rw [← six_var L b (e i),vx_port]
  have ss (i : Fin 6) : vs L s (lab.symm i).val = Si (e i) := by
    change vs L s ((labSix L b).symm (e i)).val = Si (e i)
    rw [← six_var L b (e i),vs_port]
  have fitted := FitGadgets.six (Xi ∘ e) Y Z eo (fun u v h => spacing _ _ h)
  refine ⟨⟨lab,?_,?_,placed_congr fitted (fun i _ => (xx i).symm) (fun i _ => ((ss i).trans (es i)).symm)⟩⟩
  · intro u v h
    exact show lab u ≠ lab v from fun eq => h.ne (congrArg Subtype.val (lab.injective eq))
  · simp [Kind.terminals]

include external uniq spacing near_sign in
theorem nearPlan (b : Near L) (Y Z : Int) :
    Nonempty (Plan L b.val Kind.missing (vx L X) (vs L s) Y Z) := by
  classical
  let Xi (i : Fin 7) := vx L X ((labNear L b).symm i).val
  let Si (i : Fin 7) := vs L s ((labNear L b).symm i).val
  have xx (i : Bool) : Xi (nearIx i).val = X (.inr (nearEq L b,i)) := by
    change vx L X ((labNear L b).symm (nearIx i).val).val = _
    rw [← near_var L b (nearIx i),Equiv.symm_apply_apply,vx_port]
  have ss (i : Bool) : Si (nearIx i).val = s (.inr (nearEq L b,i)) := by
    change vs L s ((labNear L b).symm (nearIx i).val).val = _
    rw [← near_var L b (nearIx i),Equiv.symm_apply_apply,vs_port]
  have xx3 : Xi 3 = X (.inr (nearEq L b,false)) := xx false
  have xx4 : Xi 4 = X (.inr (nearEq L b,true)) := xx true
  have ss3 : Si 3 = s (.inr (nearEq L b,false)) := ss false
  have ss4 : Si 4 = s (.inr (nearEq L b,true)) := ss true
  have ne : Xi 3 ≠ Xi 4 := by
    intro h
    rw [xx3,xx4] at h
    have q := within_inj L M external X uniq (show block (.inr (nearEq L b,false)) = block (.inr (nearEq L b,true)) from rfl) h
    exact Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj q))
  obtain ⟨e,eo,ea,et⟩ := OrthRelabel.seven Xi ne
  let lab := (labNear L b).trans e.symm
  have sx : Si 3 = Si 4 := by rw [ss3,ss4,near_sign]
  have e3 : e 3=3 ∨ e 3=4 := (et 3).mpr (Or.inl rfl)
  have e4 : e 4=3 ∨ e 4=4 := (et 4).mpr (Or.inr rfl)
  have keygap : Xi (e 3)+30 ≤ Xi (e 4) := by
    rcases e3 with h|h <;> rcases e4 with j|j
    · rw [h,j] at eo; omega
    · rw [h,j,xx3,xx4] at eo ⊢; exact spacing _ _ eo
    · rw [h,j,xx3,xx4] at eo ⊢; exact spacing _ _ eo
    · rw [h,j] at eo; omega
  have fitted := FitGadgets.seven (Xi ∘ e) Y Z (Si 3) keygap
  have pb : ∀ i ∈ ({3,4} : Finset (Fin 7)), Si (e i)=Si 3 := by
    intro i hi
    have h : i=3 ∨ i=4 := by
      change i ∈ ({3,4}:Finset (Fin 7)) at hi
      simpa only [mem_insert,mem_singleton] using hi
    rcases (et i).mpr h with q|q
    · rw [q]
    · rw [q,sx]
  refine ⟨⟨lab,?_,?_,placed_congr fitted (by intro i hi; rfl) (fun i hi => (pb i hi).symm)⟩⟩
  · intro u v adj
    have base : K7Strong.missing.Adj (labNear L b u) (labNear L b v) := by
      have h := (L.adj b u v).mp adj
      have aux (K : Kind) (eq : K = Kind.missing) (i j : Fin K.size) :
        K.shape.Adj i j → K7Strong.missing.Adj (finCongr (congrArg Kind.size eq) i) (finCongr (congrArg Kind.size eq) j) := by subst K; exact id
      exact aux _ b.property _ _ h
    have h := (ea (lab u) (lab v)).mp (by simpa [lab] using base)
    exact h
  · intro v w hv hw adj h
    have tm : isTerminal L v := L.terminal v w (by rw [hv]; exact hw.symm) adj
    have tm' := (near_term L b ⟨v,h⟩).mp tm
    change e.symm (labNear L b ⟨v,h⟩) ∈ ({3,4}:Finset (Fin 7))
    change labNear L b ⟨v,h⟩ ∈ ({3,4}:Finset (Fin 7)) at tm'
    rw [show ∀ i : Fin 7, i ∈ ({3,4}:Finset (Fin 7)) ↔ i=3∨i=4 by intro i; simp only [mem_insert,mem_singleton]] at *
    exact (et (e.symm (labNear L b ⟨v,h⟩))).mp (by simpa using tm')

theorem completePlan (b : Fin L.m) (h : L.kind b = Kind.seven) (Y Z : Int) :
    Nonempty (Plan L b Kind.seven (vx L X) (vs L s) Y Z) := by
  classical
  let lab : {v : Fin n // L.blk v = b} ≃ Fin 7 := (L.lab b).trans (finCongr (congrArg Kind.size h))
  refine ⟨⟨lab,?_,?_,placed_congr (FitGadgets.complete Y Z) (fun i hi => (notMem_empty i hi).elim) (fun i hi => (notMem_empty i hi).elim)⟩⟩
  · intro u v adj
    exact show lab u ≠ lab v from fun eq => adj.ne (congrArg Subtype.val (lab.injective eq))
  · intro v w hv hw adj hv'
    have tm : isTerminal L v := L.terminal v w (by rw [hv]; exact hw.symm) adj
    exact False.elim (seven_none _ h _ ((term_at L hv).mp tm))

include external uniq spacing slots grp ord opp near_sign in
theorem plans (Y Z : Fin L.m → Int) : ∀ b, Nonempty (Plan L b (L.kind b) (vx L X) (vs L s) (Y b) (Z b)) := by
  intro b
  cases h : L.kind b
  · exact sixPlan L M external X s c out uniq spacing slots grp ord opp ⟨b,h⟩ (Y b) (Z b)
  · exact completePlan L X s b h (Y b) (Z b)
  · exact nearPlan L M external X s uniq spacing near_sign ⟨b,h⟩ (Y b) (Z b)

end ModelLayout

-- Module MainH1

namespace OrthH1
open Equiv Finset OrthLabel OrthPortModel OrthWiring PortFactors ModelLayout
open OMA.S_e_topp46_3d_orth_2bend OrthBlock OrthAssemble
variable {n : Nat} {G : SimpleGraph (Fin n)}

set_option maxHeartbeats 2000000 in
theorem draw_model (L : Model G) : ∃ p r, Drawing G p r := by
  classical
  obtain ⟨M,hm,pair,external⟩ := OrthPortModel.matching L
  obtain ⟨X,s,c,out,level,levinj,matchkey,uniq,spacing,slots,grp,ord,opp,near_sign,face⟩ :=
    OrthWiring.wire M hm external
  let Xv := vx L X
  let Sv := vs L s
  let lv (b : Fin L.m) : Nat := if h : ∃ a, blockMap L a = b then level h.choose else 0
  have lvl (a : Fin (sixCount L) ⊕ Fin (nearCount L)) : lv (blockMap L a) = level a := by
    have h : ∃ v, blockMap L v = blockMap L a := ⟨a,rfl⟩
    simp only [lv,dif_pos h]
    rw [blockMap_inj L h.choose_spec]
  let Y (b : Fin L.m) : Int := 100*b.val
  let Z (b : Fin L.m) : Int := 100*lv b
  let top : Int := 100*((univ.sup lv : Nat)+1)
  have top_gt (b : Fin L.m) : Z b+15 < top := by
    have l : lv b ≤ univ.sup lv := le_sup (f:=lv) (mem_univ b)
    change 100*(lv b : Int)+15 < 100*((univ.sup lv : Nat)+1)
    omega
  have bottom_lt (b : Fin L.m) : (-50:Int) < Z b-15 := by
    change -50 < 100*(lv b:Int)-15
    omega
  have ysep : ∀ b d, b ≠ d → ∀ y, Y b-15 ≤ y → y ≤ Y b+15 → Y d-15 ≤ y → y ≤ Y d+15 → False := by
    intro b d ne y h1 h2 h3 h4
    change 100*(b.val:Int)-15 ≤ y at h1
    change y ≤ 100*(b.val:Int)+15 at h2
    change 100*(d.val:Int)-15 ≤ y at h3
    change y ≤ 100*(d.val:Int)+15 at h4
    exact ne (Fin.ext (by omega))
  have edgeports (u v : Fin n) (he : outEdge G L.blk u v) :
      ∃ a b : P L, (ver L a).val = u ∧ (ver L b).val = v ∧ M a = b ∧
        block a ≠ block b := by
    have tu : isTerminal L u := L.terminal u v he.2.2 he.2.1
    have tv : isTerminal L v := L.terminal v u he.2.2.symm he.2.1.symm
    let a := (portEq L).symm ⟨u,tu⟩
    let b := (portEq L).symm ⟨v,tv⟩
    have ea : (ver L a).val = u := congrArg Subtype.val ((portEq L).apply_symm_apply ⟨u,tu⟩)
    have eb : (ver L b).val = v := congrArg Subtype.val ((portEq L).apply_symm_apply ⟨v,tv⟩)
    have ne : block a ≠ block b := by
      intro eq
      apply he.2.2
      rw [← ea,← eb,ver_block,ver_block,eq]
    exact ⟨a,b,ea,eb,pair a b ⟨by rw [ea,eb]; exact he.2.1,ne⟩,ne⟩
  have portX (v : Fin n) (a : P L) (eq : (ver L a).val = v) : Xv v = X a := by
    rw [← eq]
    exact vx_port L X a
  have portS (v : Fin n) (a : P L) (eq : (ver L a).val = v) : Sv v = s a := by
    rw [← eq]
    exact vs_port L s a
  have portL (v : Fin n) (a : P L) (eq : (ver L a).val = v) : lv (L.blk v) = level (block a) := by
    rw [← eq,ver_block,lvl]
  have sameX (u v : Fin n) (he : outEdge G L.blk u v) : Xv u = Xv v := by
    obtain ⟨a,b,ea,eb,ma,ne⟩ := edgeports u v he
    rw [portX u a ea,portX v b eb,← ma,matchkey]
  have differentX (u v w t : Fin n) (he : outEdge G L.blk u v) (hf : outEdge G L.blk w t)
      (ne : (u,v) ≠ (w,t)) : Xv u ≠ Xv w := by
    obtain ⟨a,b,ea,eb,ma,ab⟩ := edgeports u v he
    obtain ⟨d,f,ed,ef,md,df⟩ := edgeports w t hf
    rw [portX u a ea,portX w d ed]
    intro eq
    rcases uniq a d eq with h|h
    · have h1 : u=w := ea.symm.trans ((congrArg (fun p => (ver L p).val) h).trans ed)
      have h2 : b=f := ma.symm.trans ((congrArg M h).trans md)
      have h3 : v=t := eb.symm.trans ((congrArg (fun p => (ver L p).val) h2).trans ef)
      exact ne (Prod.ext h1 h3)
    · have h1 : a=f := h.trans md
      have h2 : b=d := ma.symm.trans ((congrArg M h).trans (hm d))
      have ut : u=t := ea.symm.trans ((congrArg (fun p => (ver L p).val) h1).trans ef)
      have vw : v=w := eb.symm.trans ((congrArg (fun p => (ver L p).val) h2).trans ed)
      have hu := he.1
      have hw := hf.1
      omega
  have facing (u v : Fin n) (he : outEdge G L.blk u v) :
      (Sv u = true → Sv v = false → lv (L.blk u) < lv (L.blk v)) ∧
      (Sv v = true → Sv u = false → lv (L.blk v) < lv (L.blk u)) := by
    obtain ⟨a,b,ea,eb,ma,ab⟩ := edgeports u v he
    rw [portS u a ea,portS v b eb,portL u a ea,portL v b eb]
    have mb : M b = a := by rw [← ma,hm a]
    have an : M a ≠ a := by rw [ma]; exact fun eq => ab (congrArg block eq.symm)
    have bn : M b ≠ b := by rw [mb]; exact fun eq => ab (congrArg block eq)
    exact ⟨fun x y => by rw [← ma] at y ⊢; exact face a an x y,
      fun x y => by rw [← mb] at y ⊢; exact face b bn x y⟩
  let height (u v : Fin n) : Int :=
    if Sv u then
      if Sv v then top else Z (L.blk u)+50
    else if Sv v then Z (L.blk v)+50 else -50
  have middle_gap (a b : Fin L.m) : ¬ (Z b-15 ≤ Z a+50 ∧ Z a+50 ≤ Z b+15) := by
    intro h
    change 100*(lv b:Int)-15 ≤ 100*(lv a:Int)+50 ∧
      100*(lv a:Int)+50 ≤ 100*(lv b:Int)+15 at h
    omega
  have gap (u v : Fin n) (_ : outEdge G L.blk u v) (b : Fin L.m) :
      ¬ (Z b-15 ≤ height u v ∧ height u v ≤ Z b+15) := by
    cases hu : Sv u <;> cases hv : Sv v
    · have q := bottom_lt b
      simp [height,hu,hv]
      omega
    · simpa [height,hu,hv] using middle_gap (L.blk v) b
    · simpa [height,hu,hv] using middle_gap (L.blk u) b
    · have q := top_gt b
      simp [height,hu,hv]
      omega
  have direction (u v : Fin n) (he : outEdge G L.blk u v) (w : Fin n) (hw : w=u ∨ w=v) :
      if Sv w then Z (L.blk w)+15 < height u v else height u v < Z (L.blk w)-15 := by
    have fac := facing u v he
    rcases hw with h|h
    · subst w
      cases hu : Sv u <;> cases hv : Sv v
      · simpa [height,hu,hv] using bottom_lt (L.blk u)
      · have h := fac.2 hv hu
        simp [height,hu,hv]
        change 100*(lv (L.blk v):Int)+50 < 100*(lv (L.blk u):Int)-15
        omega
      · simp [height,hu,hv]
      · simpa [height,hu,hv] using top_gt (L.blk u)
    · subst w
      cases hu : Sv u <;> cases hv : Sv v
      · simpa [height,hu,hv] using bottom_lt (L.blk v)
      · simp [height,hu,hv]
      · have h := fac.1 hu hv
        simp [height,hu,hv]
        change 100*(lv (L.blk u):Int)+50 < 100*(lv (L.blk v):Int)-15
        omega
      · simpa [height,hu,hv] using top_gt (L.blk v)
  let D (b : Fin L.m) : Plan L b (L.kind b) Xv Sv (Y b) (Z b) :=
    Classical.choice (ModelLayout.plans L M external X s c out uniq spacing slots grp ord opp near_sign Y Z b)
  let lab (b : Fin L.m) := (D b).lab
  let K (b : Fin L.m) := (L.kind b).size
  let Sh (b : Fin L.m) := (L.kind b).shape
  let S (b : Fin L.m) := (L.kind b).terminals
  let Xlocal (b : Fin L.m) (i : Fin (K b)) := Xv ((lab b).symm i).val
  let slocal (b : Fin L.m) (i : Fin (K b)) := Sv ((lab b).symm i).val
  have local_x (v : Fin n) : Xlocal (L.blk v) (ix L.blk K lab v (L.blk v) rfl) = Xv v := by
    simp [Xlocal,ix]
  have local_s (v : Fin n) : slocal (L.blk v) (ix L.blk K lab v (L.blk v) rfl) = Sv v := by
    simp [slocal,ix]
  apply OrthAssemble.assemble G L.blk K lab Sh S Xlocal Y Z slocal
    (fun b => (D b).fitted) (fun u v e b hu hv => (D b).adj ⟨u,hu⟩ ⟨v,hv⟩ e) L.nonisolated ysep
  · intro u v he
    rw [local_x,local_x]
    exact sameX u v he
  · intro u v a b he hf ne
    rw [local_x,local_x]
    exact differentX u v a b he hf ne
  · intro u v he
    exact ⟨(D (L.blk u)).term u v rfl he.2.2.symm he.2.1 rfl,
      (D (L.blk v)).term v u rfl he.2.2 he.2.1.symm rfl⟩
  · exact gap
  · intro u v he w hw
    rw [local_s]
    exact direction u v he w hw

theorem main : OMA.R_e_topp46_3d_orth_2bend_R1_H2_R1.H1 := by
  intro n G inst degree cover
  obtain ⟨L⟩ := OrthLabel.label_model G degree (fun v => by
    obtain ⟨C,hv,card,adj⟩ := cover v
    exact ⟨C,⟨card,adj⟩,hv⟩)
  exact draw_model L

end OrthH1
#print axioms OrthH1.main
