import Mathlib.Tactic

namespace MonotonePath
abbrev P := ℕ × ℕ
def below (a b : P) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2

/-- Vertices after the start of a unit-step monotone lattice path. -/
inductive Walk : P → List P → P → Prop
  | nil (p : P) : Walk p [] p
  | stepX {a b : ℕ} {l : List P} {q : P} :
      Walk (a+1,b) l q → Walk (a,b) ((a+1,b)::l) q
  | stepY {a b : ℕ} {l : List P} {q : P} :
      Walk (a,b+1) l q → Walk (a,b) ((a,b+1)::l) q

theorem append {a b c : P} {l r : List P} (h : Walk a l b) (g : Walk b r c) :
    Walk a (l++r) c := by
  induction h with
  | nil => exact g
  | stepX _ ih => exact .stepX (ih g)
  | stepY _ ih => exact .stepY (ih g)

theorem length_sum {a b : P} {l : List P} (h : Walk a l b) :
    l.length + a.1+a.2 = b.1+b.2 := by
  induction h with
  | nil => simp
  | stepX _ ih => simp at ih ⊢; omega
  | stepY _ ih => simp at ih ⊢; omega

theorem end_mem {a b : P} {l : List P} (h : Walk a l b) : b ∈ a::l := by
  induction h with
  | nil => simp
  | stepX _ ih => exact List.mem_cons_of_mem _ ih
  | stepY _ ih => exact List.mem_cons_of_mem _ ih

theorem exists_walk (a b : P) (h : below a b) :
    ∃ l, Walk a l b := by
  induction hn : (b.1-a.1)+(b.2-a.2) using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    rcases a with ⟨x,y⟩
    rcases b with ⟨u,v⟩
    obtain ⟨hx,hy⟩ := h
    change x≤u at hx
    change y≤v at hy
    by_cases he : x=u ∧ y=v
    · obtain ⟨rfl,rfl⟩ := he
      exact ⟨[],.nil _⟩
    · by_cases hxu : x<u
      · have hb : below (x+1,y) (u,v) := ⟨by simp; omega,hy⟩
        have hlt : (u-(x+1))+(v-y)<n := by simp at hn; omega
        obtain ⟨l,hl⟩ := ih _ hlt (x+1,y) (u,v) hb rfl
        exact ⟨_,.stepX hl⟩
      · have hb : below (x,y+1) (u,v) := ⟨hx,by simp; omega⟩
        have hlt : (u-x)+(v-(y+1))<n := by simp at hn; omega
        obtain ⟨l,hl⟩ := ih _ hlt (x,y+1) (u,v) hb rfl
        exact ⟨_,.stepY hl⟩

/-- Any finite nondecreasing set of paired positions in a rectangle can be
embedded into a unit-step monotone path through that rectangle. -/
theorem extend_chain (l : List P) (a b : P) (hab : below a b)
    (hmono : l.Pairwise below) (ha : ∀ p ∈ l, below a p)
    (hb : ∀ p ∈ l, below p b) :
    ∃ path, Walk a path b ∧ ∀ p ∈ l, p ∈ a::path := by
  induction l generalizing a with
  | nil =>
    obtain ⟨w,hw⟩ := exists_walk a b hab
    exact ⟨w,hw,by simp⟩
  | cons p l ih =>
    rw [List.pairwise_cons] at hmono
    have hab' := hb p (by simp)
    obtain ⟨u,hu⟩ := exists_walk a p (ha p (by simp))
    obtain ⟨v,hv,hvl⟩ := ih p hab' hmono.2 hmono.1
      (fun q hq => hb q (by simp [hq]))
    refine ⟨u++v,append hu hv,?_⟩
    intro q hq
    have hp := end_mem hu
    rcases List.mem_cons.mp hq with rfl|hq
    · simpa only [List.cons_append] using List.mem_append_left v hp
    · have hvq := hvl q hq
      rcases List.mem_cons.mp hvq with rfl|hvq
      · simpa only [List.cons_append] using List.mem_append_left v hp
      · simpa only [List.cons_append] using List.mem_append_right (a::u) hvq

/-- The rectangle for pairing equal-length halves has exactly m vertices
in its unit path, irrespective of the split rank s. -/
theorem half_path_length {m s : ℕ} (hs : s<m) {l : List P}
    (h : Walk (0,s) l (s,m-1)) : ( (0,s)::l).length=m := by
  have hlen := length_sum h
  simp at hlen ⊢
  omega

#print axioms extend_chain
#print axioms half_path_length
end MonotonePath
