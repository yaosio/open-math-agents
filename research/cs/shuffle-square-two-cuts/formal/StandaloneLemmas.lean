import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Image
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Zip
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

-- DegreeCertificate
section

open scoped Matrix BigOperators
namespace DegreeCertificate

/-- An integer vector of even coordinate sum evaluates to an even vector on a
matrix whose entries have constant parity along each row. -/
theorem even_mulVec {ι κ : Type*} [Fintype κ]
    (D : Matrix ι κ ℤ) (x : κ → ℤ)
    (hpar : ∀ i, ∃ b : ℤ, ∀ j, D i j % 2 = b % 2)
    (he : Even (∑ j, x j)) : ∀ i, ∃ k : ℤ, (D *ᵥ x) i = 2*k := by
  classical
  obtain ⟨v,hv⟩ := he
  intro i
  obtain ⟨b,hb⟩ := hpar i
  let q (j : κ) : ℤ := (D i j-b)/2
  have hrow (j : κ) : D i j = b+2*q j := by
    dsimp [q]
    have := hb j
    omega
  refine ⟨b*v + ∑ j, q j*x j, ?_⟩
  rw [Matrix.mulVec_apply_eq_sum]
  simp_rw [hrow,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [hv]
  ring

/-- An integer certificate for solving degree/balance equations with
nonnegative integer coefficients. Only the right-inverse identity is needed;
a checker can verify both scaled inverse identities if desired. -/
theorem solve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M D : Matrix ι ι ℤ) (x : ι → ℤ)
    (hinv : M * D = (2 : ℤ) • (1 : Matrix ι ι ℤ))
    (hpar : ∀ i, ∃ b : ℤ, ∀ j, D i j % 2 = b % 2)
    (he : Even (∑ j, x j)) (hn : ∀ i, 0 ≤ (D *ᵥ x) i) :
    ∃ u : ι → ℕ, M *ᵥ (fun i => (u i : ℤ)) = x := by
  classical
  choose z hz using even_mulVec D x hpar he
  have h1 : D *ᵥ x = (2 : ℤ) • z := by
    funext i
    simpa only [Pi.smul_apply,smul_eq_mul] using hz i
  have h2 : (2 : ℤ) • (M *ᵥ z) = (2 : ℤ) • x := by
    rw [← Matrix.mulVec_smul, ← h1, Matrix.mulVec_mulVec, hinv,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have h3 : M *ᵥ z = x := by
    funext i
    have hh := congrFun h2 i
    simp only [Pi.smul_apply,smul_eq_mul] at hh
    omega
  have hp (i : ι) : 0 ≤ z i := by
    have hh := hn i
    rw [hz i] at hh
    omega
  refine ⟨fun i => (z i).toNat, ?_⟩
  have hc : (fun i => ((z i).toNat : ℤ)) = z := by
    funext i
    exact Int.toNat_of_nonneg (hp i)
  rw [hc,h3]

/-- Nonnegativity on every ray proves nonnegativity at every nonnegative
rational combination of those rays. This is the inference used at each leaf. -/
theorem cone_nonneg {ι κ ρ : Type*} [Fintype κ] [Fintype ρ]
    (D : Matrix ι κ ℚ) (ray : ρ → κ → ℚ) (coeff : ρ → ℚ) (x : κ → ℚ)
    (hx : x = ∑ j, coeff j • ray j) (hc : ∀ j, 0 ≤ coeff j)
    (hr : ∀ i j, 0 ≤ (D *ᵥ ray j) i) : ∀ i, 0 ≤ (D *ᵥ x) i := by
  classical
  intro i
  rw [hx,Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hc j) (hr i j))

#print axioms solve
#print axioms cone_nonneg
end DegreeCertificate
end

-- SignTree
section

open Finset
namespace SignCertificate

variable {ι : Type*} [Fintype ι]
def dot (f x : ι → ℤ) : ℤ := ∑ i, f i * x i

/-- A positive integer combination of known nonnegative rows certifies
a new row without computing vertices or the geometry of a cone. -/
theorem nonneg_of_combo {κ : Type*} [Fintype κ]
    (f x : ι → ℤ) (g : κ → ι → ℤ) (c : κ → ℕ) (d : ℕ) (hd : 0 < d)
    (he : ∀ j, ∑ i, (c i : ℤ) * g i j = (d : ℤ) * f j)
    (hg : ∀ i, 0 ≤ dot (g i) x) : 0 ≤ dot f x := by
  have hsum : 0 ≤ ∑ i, (c i : ℤ) * dot (g i) x :=
    sum_nonneg fun i _ => mul_nonneg (Int.ofNat_nonneg _) (hg i)
  have heq : (∑ i, (c i : ℤ) * dot (g i) x) = (d : ℤ) * dot f x := by
    unfold dot
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,he]
  rw [heq] at hsum
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  exact nonneg_of_mul_nonneg_right hsum hd'

/-- A branch chooses one of two opposite linear inequalities; a leaf
requires a finite list of row inequalities. -/
inductive Tree (ι : Type*) where
  | leaf (rows : List (ι → ℤ))
  | split (f : ι → ℤ) (yes no : Tree ι)

def eval (x : ι → ℤ) : Tree ι → List (ι → ℤ)
  | .leaf rows => rows
  | .split f yes no => if 0 ≤ dot f x then eval x yes else eval x no

/-- The semantic invariant that a row has been certified by the path. -/
def Follows (path : List (ι → ℤ)) (f : ι → ℤ) : Prop :=
  ∀ x : ι → ℤ, (∀ g ∈ path, 0 ≤ dot g x) → 0 ≤ dot f x

def Valid (path : List (ι → ℤ)) : Tree ι → Prop
  | .leaf rows => ∀ f ∈ rows, Follows path f
  | .split f yes no => Valid (f :: path) yes ∧ Valid ((fun i => - f i) :: path) no

theorem dot_neg (f x : ι → ℤ) : dot (fun i => -f i) x = - dot f x := by
  simp [dot,neg_mul]

/-- Any verified finite sign-splitting tree covers *all* inputs that
satisfy the initial forms, including every boundary point. -/
theorem sound (x : ι → ℤ) (T : Tree ι) (path : List (ι → ℤ))
    (hT : Valid path T) (hx : ∀ f ∈ path, 0 ≤ dot f x) :
    ∀ row ∈ eval x T, 0 ≤ dot row x := by
  induction T generalizing path with
  | leaf rows =>
    exact fun row h => hT row h x hx
  | split f yes no ihY ihN =>
    unfold eval
    split_ifs with h
    · apply ihY (f::path) hT.1
      intro g hg
      rcases List.mem_cons.mp hg with rfl|hg
      · exact h
      · exact hx g hg
    · apply ihN ((fun i => -f i)::path) hT.2
      intro g hg
      rcases List.mem_cons.mp hg with rfl|hg
      · rw [dot_neg]
        omega
      · exact hx g hg

#print axioms nonneg_of_combo
#print axioms sound
end SignCertificate
end

-- OrderedPairs
section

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
end

-- MonotonePath
section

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
end

-- HalfPairs
section

namespace MonotonePath

/-- Pair the two ordered halves of a list of slot numbers. The two projections
have exactly the original multiplicities, and one monotone m-vertex path
supports all the pairs. This is the finite initial cone-cover argument. -/
theorem initial_support (l : List ℕ) (m h : ℕ) (hm : 0<m)
    (hlen : l.length = 2*h) (hsort : l.Pairwise (· ≤ ·))
    (hbound : ∀ i ∈ l, i<m) :
    ∃ s < m, ∃ path : List P, Walk (0,s) path (s,m-1) ∧
      ∃ pairs : List P, (∀ p ∈ pairs, p ∈ (0,s)::path) ∧
        ∀ i, (pairs.map Prod.fst).count i + (pairs.map Prod.snd).count i = l.count i := by
  let a := l.take h
  let b := l.drop h
  have ha : a.length=h := by simp [a,hlen]; omega
  have hb : b.length=h := by simp [b,hlen]; omega
  let pairs := a.zip b
  have hfst : pairs.map Prod.fst = a := List.map_fst_zip (by omega)
  have hsnd : pairs.map Prod.snd = b := List.map_snd_zip (by omega)
  have hp : pairs.Pairwise below := by
    have h1 : (pairs.map Prod.fst).Pairwise (· ≤ ·) := by rw [hfst]; exact hsort.take
    have h2 : (pairs.map Prod.snd).Pairwise (· ≤ ·) := by rw [hsnd]; exact hsort.drop
    exact (List.pairwise_map.mp h1).and (List.pairwise_map.mp h2)
  have hcounts (i : ℕ) : (pairs.map Prod.fst).count i+(pairs.map Prod.snd).count i=l.count i := by
    rw [hfst,hsnd,← List.count_append]
    simp [a,b]
  by_cases h0 : h=0
  · have he : pairs=[] := by simp [pairs,a,h0]
    obtain ⟨path,hp⟩ := exists_walk (0,0) (0,m-1) (by constructor <;> simp)
    exact ⟨0,hm,path,hp,pairs,by simp [he],hcounts⟩
  · have hn : b ≠ [] := by
      intro he; rw [he] at hb; simp at hb; omega
    obtain ⟨s,tail,hs⟩ := List.exists_cons_of_ne_nil hn
    have hsmem : s∈l.drop h := by change s∈b; simp [hs]
    have hsl : s∈l := List.mem_of_mem_drop hsmem
    have hsm := hbound s hsl
    have hbpair : b.Pairwise (· ≤ ·) := hsort.drop
    rw [hs,List.pairwise_cons] at hbpair
    have hlow : ∀ p∈pairs, below (0,s) p := by
      intro p hp
      have hbmem : p.2∈b := by rw [← hsnd]; exact List.mem_map_of_mem hp
      rw [hs,List.mem_cons] at hbmem
      exact ⟨Nat.zero_le _, hbmem.elim (fun eq=>by rw [eq]) (hbpair.1 _)⟩
    have hhigh : ∀ p∈pairs, below p (s,m-1) := by
      intro p hp
      have haMem : p.1∈l.take h := by change p.1∈a; rw [← hfst]; exact List.mem_map_of_mem hp
      have hbMem : p.2∈l.drop h := by change p.2∈b; rw [← hsnd]; exact List.mem_map_of_mem hp
      exact ⟨hsort.rel_of_mem_take_of_mem_drop haMem hsmem, by
        have hh := hbound p.2 (List.mem_of_mem_drop hbMem)
        omega⟩
    obtain ⟨path,hw,hmem⟩ := extend_chain pairs (0,s) (s,m-1)
      ⟨Nat.zero_le _,by omega⟩ hp hlow hhigh
    exact ⟨s,hsm,path,hw,pairs,hmem,hcounts⟩

#print axioms initial_support
end MonotonePath
end
