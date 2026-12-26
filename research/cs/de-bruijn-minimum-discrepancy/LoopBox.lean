import Lean

/-!
A structural reduction for balanced cyclic-word walks. Coordinates represent
relative prefix counts. Each constant-letter run of length n saturates all
pairwise difference intervals involving that letter. Consequently the extreme
one-sided comparisons form a partial order, and when n = 2 every interval is
determined by that partial order.
-/
namespace LoopBox

variable {I S : Type}
variable (good : S → Prop) (d : S → I → Int) (lo : I → I → Int) (n : Int)

def Bounds : Prop := ∀ s, good s → ∀ i j, i ≠ j →
    lo i j ≤ d s i - d s j ∧ d s i - d s j ≤ lo i j + n

def Runs : Prop := ∀ i, ∃ s t, good s ∧ good t ∧
    d t i = d s i - n ∧ ∀ j, j ≠ i → d t j = d s j

theorem pair_extreme (hb : Bounds good d lo n) (hr : Runs good d n)
    {i j : I} (hij : i ≠ j) :
    ∃ s t, good s ∧ good t ∧ d s i - d s j = lo i j + n ∧
      d t i - d t j = lo i j := by
  obtain ⟨s,t,hs,ht,hi,hrest⟩ := hr i
  have hj := hrest j (Ne.symm hij)
  have hs' := hb s hs i j hij
  have ht' := hb t ht i j hij
  exact ⟨s,t,hs,ht,by omega,by omega⟩

theorem offset_symm (hb : Bounds good d lo n) (hr : Runs good d n)
    {i j : I} (hij : i ≠ j) : lo j i = -n - lo i j := by
  obtain ⟨s,t,hs,ht,h1,h2⟩ := pair_extreme good d lo n hb hr hij
  have h3 := hb s hs j i (Ne.symm hij)
  have h4 := hb t ht j i (Ne.symm hij)
  omega

def Rel (i j : I) : Prop := i = j ∨ lo i j = 0

theorem rel_refl (i : I) : Rel lo i i := Or.inl rfl

theorem rel_trans (hb : Bounds good d lo n) (hr : Runs good d n)
    (hz : ∃ s, good s ∧ ∀ i, d s i = 0)
    {i j k : I} (hij : Rel lo i j) (hjk : Rel lo j k) : Rel lo i k := by
  rcases hij with rfl | h1
  · exact hjk
  rcases hjk with rfl | h2
  · exact Or.inr h1
  by_cases hik : i = k
  · exact Or.inl hik
  obtain ⟨s,t,hs,ht,_,hlo⟩ := pair_extreme good d lo n hb hr hik
  have a : d t j ≤ d t i := by
    by_cases he : i = j
    · rw [he]; omega
    have ha := hb t ht i j he
    omega
  have b : d t k ≤ d t j := by
    by_cases he : j = k
    · rw [he]; omega
    have hb' := hb t ht j k he
    omega
  obtain ⟨z,hzg,hzd⟩ := hz
  have h0 := hb z hzg i k hik
  rw [hzd i, hzd k] at h0
  exact Or.inr (by omega)

theorem rel_antisymm (hn : 0 < n) (hb : Bounds good d lo n)
    (hr : Runs good d n) {i j : I} (hij : Rel lo i j)
    (hji : Rel lo j i) : i = j := by
  rcases hij with h | h1
  · exact h
  rcases hji with h | h2
  · exact h.symm
  apply Classical.byContradiction
  intro hne
  have he := offset_symm good d lo n hb hr hne
  omega

theorem width_two (hb : Bounds good d lo 2) (hr : Runs good d 2)
    (hz : ∃ s, good s ∧ ∀ i, d s i = 0) {i j : I} (hij : i ≠ j) :
    (lo i j = 0 ∧ lo j i = -2) ∨
    (lo i j = -1 ∧ lo j i = -1) ∨
    (lo i j = -2 ∧ lo j i = 0) := by
  obtain ⟨z,hzg,hzd⟩ := hz
  have h0 := hb z hzg i j hij
  rw [hzd i, hzd j] at h0
  have he := offset_symm good d lo 2 hb hr hij
  omega

/-! In addition, pairwise offsets obey a directed triangle law. -/
theorem lower_triangle (hb : Bounds good d lo n) (hr : Runs good d n)
    {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    lo i j + lo j k ≤ lo i k := by
  obtain ⟨s,t,hs,ht,hi,hrest⟩ := hr i
  have hj := hrest j (Ne.symm hij)
  have hk := hrest k (Ne.symm hik)
  have h1 := hb s hs i j hij
  have h2 := hb t ht i j hij
  have h3 := hb s hs i k hik
  have h4 := hb t ht i k hik
  have h5 := hb t ht j k hjk
  omega

/-- Sufficient local conditions for a box to contain a saturating run
in every coordinate. This does not assert a single traversing word. -/
def MetricBox : Prop :=
    (0 ≤ n) ∧
    (∀ i j, i ≠ j → -n ≤ lo i j ∧ lo i j ≤ 0) ∧
    (∀ i j, i ≠ j → lo j i = -n - lo i j) ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → lo i j + lo j k ≤ lo i k)

def post [DecidableEq I] (i j : I) : Int :=
  if j = i then 0 else -lo i j

def pre [DecidableEq I] (i j : I) : Int :=
  if j = i then n else -lo i j

theorem run_box_feasible [DecidableEq I] (hm : MetricBox lo n) (i : I) :
    (∀ j, 0 ≤ post lo i j ∧ post lo i j ≤ n ∧
      0 ≤ pre lo n i j ∧ pre lo n i j ≤ n) ∧
    (∀ a b, a ≠ b →
      lo a b ≤ post lo i a - post lo i b ∧
      post lo i a - post lo i b ≤ lo a b + n ∧
      lo a b ≤ pre lo n i a - pre lo n i b ∧
      pre lo n i a - pre lo n i b ≤ lo a b + n) := by
  obtain ⟨hn,hr,hs,ht⟩ := hm
  constructor
  · intro j
    by_cases h : j = i
    · simp [post,pre,h,hn]
    · have h' := hr i j (Ne.symm h)
      simp [post,pre,h]
      omega
  · intro a b hab
    by_cases hai : a = i
    · subst a
      have hh := hr i b hab
      simp [post,pre,Ne.symm hab]
      omega
    by_cases hbi : b = i
    · subst b
      have hh := hr i a (Ne.symm hab)
      have hs' := hs i a (Ne.symm hab)
      simp [post,pre,hai]
      omega
    · have h1 := ht i a b (Ne.symm hai) hab (Ne.symm hbi)
      have h2 := ht i b a (Ne.symm hbi) (Ne.symm hab) (Ne.symm hai)
      have h3 := hs a b hab
      simp [post,pre,hai,hbi]
      omega

/-! Rounding a coordinatewise average preserves every integral
difference bound. Thus compatible local runs can be mixed without needing
a fractional-state computation. -/
theorem sum_diff_le {A : Type} (xs : List A) (f g : A → Int) (B : Int)
    (h : ∀ x ∈ xs, f x - g x ≤ B) :
    (xs.map f).sum - (xs.map g).sum ≤ (xs.length : Int) * B := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ as, f x - g x ≤ B := by
      intro x hx
      exact h x (by simp [hx])
    have hs := ih ht
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ]
    rw [Int.add_mul, Int.one_mul]
    omega

theorem floor_diff_le {x y B n : Int} (hn : 0 < n)
    (h : x - y ≤ n * B) : x / n - y / n ≤ B := by
  have h1 : x ≤ y + n * B := by omega
  have h2 := Int.ediv_le_ediv hn h1
  rw [Int.add_mul_ediv_left y B (by omega : n ≠ 0)] at h2
  omega

def avg (xs : List (I → Int)) (i : I) : Int :=
    ((xs.map fun d => d i).sum) / (xs.length : Int)

theorem average_preserves_difference (xs : List (I → Int))
    (hne : xs.length > 0) {i j : I} {B : Int}
    (h : ∀ v ∈ xs, v i - v j ≤ B) : avg xs i - avg xs j ≤ B := by
  have hs := sum_diff_le xs (fun v => v i) (fun v => v j) B h
  exact floor_diff_le (by omega : 0 < (xs.length : Int)) hs

theorem average_replace (a b : List (I → Int)) (x y : I → Int)
    (i : I) (c : Int)
    (h : y i = x i + ((a ++ x :: b).length : Int) * c) :
    avg (a ++ y :: b) i = avg (a ++ x :: b) i + c := by
  unfold avg
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    List.length_append, List.length_cons, Int.natCast_add, Int.natCast_succ]
  simp only [List.length_append, List.length_cons, Int.natCast_add, Int.natCast_succ] at h
  rw [h]
  have hn : ((a.length : Int) + ((b.length : Int) + 1)) ≠ 0 := by omega
  have he : (a.map fun d => d i).sum +
      (x i + ((a.length : Int) + ((b.length : Int) + 1)) * c +
        (b.map fun d => d i).sum) =
      ((a.map fun d => d i).sum + (x i + (b.map fun d => d i).sum)) +
      ((a.length : Int) + ((b.length : Int) + 1)) * c := by omega
  rw [he, Int.add_mul_ediv_left _ _ hn]

/-! A length-n word mixes endpoints of its individual saturating
runs. The read/unread lists describe an arbitrary cut in the word. -/
def mixed {A : Type} (before after : A → I → Int)
    (read unread : List A) : List (I → Int) :=
    read.map after ++ unread.map before

theorem mixed_preserves_difference {A : Type} (before after : A → I → Int)
    (read unread : List A) (hne : read.length + unread.length > 0)
    {i j : I} {B : Int}
    (hbefore : ∀ a, before a i - before a j ≤ B)
    (hafter : ∀ a, after a i - after a j ≤ B) :
    avg (mixed before after read unread) i -
      avg (mixed before after read unread) j ≤ B := by
  apply average_preserves_difference
  · simpa [mixed] using hne
  · intro v hv
    simp only [mixed, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨a,_,rfl⟩ | ⟨a,_,rfl⟩
    · exact hafter a
    · exact hbefore a

theorem mixed_step {A : Type} (before after : A → I → Int)
    (read unread : List A) (a : A) (i : I) (N : Nat) (c : Int)
    (hlen : read.length + 1 + unread.length = N)
    (h : after a i = before a i + (N : Int) * c) :
    avg (mixed before after (read ++ [a]) unread) i =
      avg (mixed before after read (a :: unread)) i + c := by
  have hlen' : ((read.map after) ++ before a :: (unread.map before)).length = N := by
    simp only [List.length_append, List.length_map, List.length_cons]
    omega
  have h' : after a i = before a i +
      (((read.map after) ++ before a :: (unread.map before)).length : Int) * c := by
    rw [hlen']
    exact h
  have q := average_replace (read.map after) (unread.map before) (before a) (after a) i c h'
  simpa [mixed, List.map_append, List.append_assoc] using q

end LoopBox
#print axioms LoopBox.rel_trans
#print axioms LoopBox.rel_antisymm
#print axioms LoopBox.width_two

#print axioms LoopBox.lower_triangle
#print axioms LoopBox.run_box_feasible

#print axioms LoopBox.average_preserves_difference
#print axioms LoopBox.average_replace

#print axioms LoopBox.mixed_preserves_difference
#print axioms LoopBox.mixed_step
