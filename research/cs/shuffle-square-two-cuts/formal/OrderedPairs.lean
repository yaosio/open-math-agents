import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

namespace OrderedPairs

/-- Same position-selection definition as the upstream statement. -/
def pick {α : Type*} (w : List α) (S : Finset ℕ) : List α :=
  ((List.range w.length).filter (· ∈ S)).filterMap fun i => w[i]?

def IsShuffleSquare {α : Type*} [DecidableEq α] (w : List α) : Prop :=
  ∃ S : Finset ℕ, pick w S = pick w ((Finset.range w.length) \ S)

inductive Mix {α : Type*} : List α → List α → List α → Prop
  | nil : Mix [] [] []
  | red {a : α} {r b w : List α} : Mix r b w → Mix (a::r) b (a::w)
  | blue {a : α} {r b w : List α} : Mix r b w → Mix r (a::b) (a::w)

private theorem mem_shift {S : Finset ℕ} {i : ℕ} :
    i+1 ∈ S.image Nat.succ ↔ i ∈ S := by simp [Finset.mem_image]

private theorem pick_red {α : Type*} (a : α) (w : List α) (S : Finset ℕ) :
    pick (a::w) (insert 0 (S.image Nat.succ)) = a :: pick w S := by
  simp [pick,List.range_succ_eq_map,List.filter_map,List.filterMap_map,Function.comp_def]

private theorem pick_blue {α : Type*} (a : α) (w : List α) (S : Finset ℕ) :
    pick (a::w) (S.image Nat.succ) = pick w S := by
  simp [pick,List.range_succ_eq_map,List.filter_map,List.filterMap_map,Function.comp_def]

private theorem comp_red (N : ℕ) (S : Finset ℕ) :
    Finset.range (N+1) \ insert 0 (S.image Nat.succ) =
    (Finset.range N \ S).image Nat.succ := by
  ext i
  cases i <;> simp

private theorem comp_blue (N : ℕ) (S : Finset ℕ) :
    Finset.range (N+1) \ (S.image Nat.succ) =
    insert 0 ((Finset.range N \ S).image Nat.succ) := by
  ext i
  cases i <;> simp

theorem Mix.pick {α : Type*} {r b w : List α} (h : Mix r b w) :
    ∃ S : Finset ℕ, pick w S = r ∧ pick w (Finset.range w.length \ S) = b := by
  induction h with
  | nil => exact ⟨∅,rfl,rfl⟩
  | @red a r b w _ ih =>
    obtain ⟨S,hr,hb⟩ := ih
    refine ⟨insert 0 (S.image Nat.succ),?_ ,?_⟩
    · rw [pick_red,hr]
    · rw [List.length_cons,comp_red,pick_blue,hb]
  | @blue a r b w _ ih =>
    obtain ⟨S,hr,hb⟩ := ih
    refine ⟨S.image Nat.succ,?_ ,?_⟩
    · rw [pick_blue,hr]
    · rw [List.length_cons,comp_blue,pick_red,hb]

theorem Mix.square {α : Type*} [DecidableEq α] {r w : List α} (h : Mix r r w) :
    IsShuffleSquare w := by
  obtain ⟨S,hr,hb⟩ := h.pick
  exact ⟨S,hr.trans hb.symm⟩

theorem Mix.append {α : Type*} {r b w r' b' w' : List α}
    (h : Mix r b w) (h' : Mix r' b' w') : Mix (r++r') (b++b') (w++w') := by
  induction h with
  | nil => exact h'
  | red _ ih => exact .red ih
  | blue _ ih => exact .blue ih

theorem Mix.replicates {α : Type*} (a : α) (r b : ℕ) :
    Mix (List.replicate r a) (List.replicate b a) (List.replicate (r+b) a) := by
  induction r with
  | zero =>
    induction b with
    | zero => exact .nil
    | succ b ih => exact .blue ih
  | succ r ih =>
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ]
    exact .red ih

/-- Count-based reconstruction of a sorted list of slot indices. -/
private def buckets (N : ℕ) (L : List ℕ) : List ℕ :=
  (List.range N).flatMap fun i => List.replicate (L.count i) i

private theorem count_bucket_keys (L keys : List ℕ) (h : keys.Nodup) (j : ℕ) :
    ((keys.flatMap fun i => List.replicate (L.count i) i).count j) =
      if j ∈ keys then L.count j else 0 := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨hk,hn⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.count_append,ih hn,List.count_replicate]
    by_cases e : j = k
    · subst k; simp [hk]
    · simp [Ne.symm e,e]

theorem buckets_eq (N : ℕ) (L : List ℕ) (hs : L.Pairwise (· ≤ ·))
    (hb : ∀ j ∈ L, j < N) : buckets N L = L := by
  have hp : (buckets N L).Perm L := by
    apply List.perm_iff_count.mpr
    intro j
    rw [buckets,count_bucket_keys L _ List.nodup_range]
    by_cases h : j < N
    · simp [h]
    · have hnot : j ∉ L := fun hj => h (hb j hj)
      simp [h,List.count_eq_zero.mpr hnot]
  apply hp.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hab hba) _ hs
  rw [buckets,List.pairwise_flatMap]
  constructor
  · intro i hi; simp
  · apply List.pairwise_le_range.imp
    intro i j hij x hx y hy
    rw [List.eq_of_mem_replicate hx,List.eq_of_mem_replicate hy]
    exact hij

structure Pair where
  p : ℕ
  q : ℕ
  weight : ℕ

def reds (pairs : List Pair) : List ℕ := pairs.flatMap fun a => List.replicate a.weight a.p
def blues (pairs : List Pair) : List ℕ := pairs.flatMap fun a => List.replicate a.weight a.q

def rowWord {α : Type*} (N : ℕ) (symbol : ℕ → α) (len : ℕ → ℕ) : List α :=
  (List.range N).flatMap fun i => List.replicate (len i) (symbol i)

private theorem trace_eq {α : Type*} (pairs : List Pair) (symbol : ℕ → α)
    (heq : ∀ a ∈ pairs, symbol a.p = symbol a.q) :
    (reds pairs).map symbol = (blues pairs).map symbol := by
  induction pairs with
  | nil => rfl
  | cons a as ih =>
    have h := heq a (by simp)
    have hs := ih (fun b hb => heq b (by simp [hb]))
    simp [reds,blues,List.map_replicate,h,show (as.flatMap fun a => List.replicate a.weight a.p).map symbol = _ from hs]

private theorem sorted_reds (pairs : List Pair) (hs : pairs.Pairwise fun a b => a.p ≤ b.p) :
    (reds pairs).Pairwise (· ≤ ·) := by
  rw [reds,List.pairwise_flatMap]
  refine ⟨fun _ _ => by simp, hs.imp ?_⟩
  intro a b hab x hx y hy
  simpa [List.eq_of_mem_replicate hx,List.eq_of_mem_replicate hy] using hab

private theorem sorted_blues (pairs : List Pair) (hs : pairs.Pairwise fun a b => a.q ≤ b.q) :
    (blues pairs).Pairwise (· ≤ ·) := by
  rw [blues,List.pairwise_flatMap]
  refine ⟨fun _ _ => by simp, hs.imp ?_⟩
  intro a b hab x hx y hy
  simpa [List.eq_of_mem_replicate hx,List.eq_of_mem_replicate hy] using hab

private theorem mix_buckets {α : Type*} (keys : List ℕ) (symbol : ℕ → α)
    (r b len : ℕ → ℕ) (h : ∀ i ∈ keys, len i = r i+b i) :
    Mix (keys.flatMap fun i => List.replicate (r i) (symbol i))
        (keys.flatMap fun i => List.replicate (b i) (symbol i))
        (keys.flatMap fun i => List.replicate (len i) (symbol i)) := by
  induction keys with
  | nil => exact .nil
  | cons i is ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,h i (by simp)]
    exact (Mix.replicates _ _ _).append (ih (fun j hj => h j (by simp [hj])))

/-- An ordered list of same-symbol pairs with integral weights gives two equal
traces whose merge is the prescribed slot word. Loop pairs contribute twice. -/
theorem ordered_pairs_sound {α : Type*} [DecidableEq α] (N : ℕ)
    (pairs : List Pair) (symbol : ℕ → α) (len : ℕ → ℕ)
    (hp : pairs.Pairwise fun a b => a.p ≤ b.p)
    (hq : pairs.Pairwise fun a b => a.q ≤ b.q)
    (hbound : ∀ a ∈ pairs, a.p < N ∧ a.q < N)
    (hsym : ∀ a ∈ pairs, symbol a.p = symbol a.q)
    (hdeg : ∀ i < N, len i = (reds pairs).count i + (blues pairs).count i) :
    IsShuffleSquare (rowWord N symbol len) := by
  have hred : buckets N (reds pairs) = reds pairs := by
    apply buckets_eq _ _ (sorted_reds pairs hp)
    intro j hj
    obtain ⟨a,ha,hja⟩ := List.mem_flatMap.mp hj
    rw [List.eq_of_mem_replicate hja]
    exact (hbound a ha).1
  have hblue : buckets N (blues pairs) = blues pairs := by
    apply buckets_eq _ _ (sorted_blues pairs hq)
    intro j hj
    obtain ⟨a,ha,hja⟩ := List.mem_flatMap.mp hj
    rw [List.eq_of_mem_replicate hja]
    exact (hbound a ha).2
  have hm := mix_buckets (List.range N) symbol (fun i => (reds pairs).count i)
    (fun i => (blues pairs).count i) len (fun i hi => hdeg i (List.mem_range.mp hi))
  have hr := congrArg (List.map symbol) hred
  have hb := congrArg (List.map symbol) hblue
  simp only [buckets,List.map_flatMap,List.map_replicate] at hr hb
  rw [hr,hb,trace_eq pairs symbol hsym] at hm
  exact hm.square

/-- Explicit incident-endpoint sum equals the list-count formulation. -/
def degree (pairs : List Pair) (i : ℕ) : ℕ :=
  (pairs.map fun a => (if a.p=i then a.weight else 0) + (if a.q=i then a.weight else 0)).sum

theorem degree_eq_counts (pairs : List Pair) (i : ℕ) :
    degree pairs i = (reds pairs).count i + (blues pairs).count i := by
  induction pairs with
  | nil => rfl
  | cons a as ih =>
    change (if a.p=i then a.weight else 0) + (if a.q=i then a.weight else 0) + degree as i = _
    rw [ih]
    simp [reds,blues,List.count_replicate]
    omega

theorem ordered_pairs_degree_sound {α : Type*} [DecidableEq α] (N : ℕ)
    (pairs : List Pair) (symbol : ℕ → α) (len : ℕ → ℕ)
    (hp : pairs.Pairwise fun a b => a.p ≤ b.p)
    (hq : pairs.Pairwise fun a b => a.q ≤ b.q)
    (hbound : ∀ a ∈ pairs, a.p < N ∧ a.q < N)
    (hsym : ∀ a ∈ pairs, symbol a.p = symbol a.q)
    (hdeg : ∀ i < N, len i = degree pairs i) :
    IsShuffleSquare (rowWord N symbol len) :=
  ordered_pairs_sound N pairs symbol len hp hq hbound hsym
    (fun i hi => (hdeg i hi).trans (degree_eq_counts pairs i))

#print axioms Mix.pick
#print axioms ordered_pairs_sound
#print axioms ordered_pairs_degree_sound
end OrderedPairs
