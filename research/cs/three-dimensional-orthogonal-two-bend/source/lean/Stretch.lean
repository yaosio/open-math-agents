import OMAStatements.S_e_topp46_3d_orth_2bend
import Mathlib.Tactic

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

#print axioms triple_ray_map
#print axioms drawing_map
end OrthStretch
