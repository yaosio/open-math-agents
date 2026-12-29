import Glue
import LocalData
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace PrismLocal
open SimpleGraph

abbrev Idx := Fin 10

def pick {α : Type} [Inhabited α] (tab : List (α × α)) (idx : Idx) (red : Bool) : α :=
  let row := tab.getD idx.val default
  if red then row.1 else row.2

def EGraph {n : ℕ} (es : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u,v) ∈ es ∨ (v,u) ∈ es)
  symm := ⟨fun u v h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

instance {n : ℕ} (es : List (Fin n × Fin n)) : DecidableRel (EGraph es).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u,v) ∈ es ∨ (v,u) ∈ es)))

def short (idx : Idx) (red : Bool) := EGraph (pick shortTable idx red)
def long (idx : Idx) (red : Bool) := EGraph (pick longTable idx red)
instance (idx : Idx) (red : Bool) : DecidableRel (short idx red).Adj := inferInstanceAs (DecidableRel (EGraph (pick shortTable idx red)).Adj)
instance (idx : Idx) (red : Bool) : DecidableRel (long idx red).Adj := inferInstanceAs (DecidableRel (EGraph (pick longTable idx red)).Adj)

def g (idx : Idx) (red : Bool) (x : Fin 8) : Fin 16 := (pick fTable idx red).getD x.val 0
def trail (idx : Idx) (red : Bool) (x : Fin 16) : List (Fin 16) := (pick pathTable idx red).getD x.val []
def cov (idx : Idx) (red : Bool) (x : Fin 16) : Fin 8 := (pick coverTable idx red).getD x.val 0

def t : Fin 8 ↪ Fin 16 := ⟨fun x => ⟨x.val,by omega⟩,fun x y h => Fin.ext (congrArg (fun z : Fin 16 => z.val) h)⟩

def walkOk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) : List (Fin n) → Bool
  | [] => true
  | y::ys => decide (G.Adj x y) && walkOk G y ys

def endpoint {n : ℕ} (x : Fin n) : List (Fin n) → Fin n
  | [] => x
  | y::ys => endpoint y ys

theorem walkOk_sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n) (p : List (Fin n)) (h : walkOk G x p = true) : G.Reachable x (endpoint x p) := by
  induction p generalizing x with
  | nil => exact Reachable.rfl
  | cons y ys ih =>
    simp [walkOk] at h
    exact h.1.reachable.trans (ih y h.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma trails_valid : ∀ (idx : Idx) (red : Bool) (x : Fin 16),
    walkOk (long idx red) x (trail idx red x) = true := by decide

lemma toRoot (idx : Idx) (red : Bool) (x : Fin 16) :
    (long idx red).Reachable x (endpoint x (trail idx red x)) :=
  walkOk_sound _ _ _ (trails_valid idx red x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma local_eq : ∀ (idx : Idx) (red : Bool) (x y : Fin 8),
    (short idx red).Adj x y → endpoint (g idx red x) (trail idx red (g idx red x)) =
      endpoint (g idx red y) (trail idx red (g idx red y)) := by decide

lemma local_reachable (idx : Idx) (red : Bool) (x y : Fin 8) (h : (short idx red).Adj x y) :
    (long idx red).Reachable (g idx red x) (g idx red y) := by
  have h1 := toRoot idx red (g idx red x)
  have h2 := toRoot idx red (g idx red y)
  rw [local_eq idx red x y h] at h1
  exact h1.trans h2.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma cover_eq : ∀ (idx : Idx) (red : Bool) (z : Fin 16),
    endpoint z (trail idx red z) = endpoint (g idx red (cov idx red z)) (trail idx red (g idx red (cov idx red z))) := by decide

lemma local_cover (idx : Idx) (red : Bool) (z : Fin 16) :
    ∃ x, (long idx red).Reachable z (g idx red x) := by
  refine ⟨cov idx red z,?_⟩
  have h1 := toRoot idx red z
  rw [cover_eq] at h1
  exact h1.trans (toRoot idx red (g idx red (cov idx red z))).symm

def dc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) : ℕ :=
    (Finset.univ.filter (G.Adj x)).card

lemma deg_dc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) : PrismGlue.deg G x = dc G x := by
  unfold PrismGlue.deg dc
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype (G.Adj x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma local_deg0 : ∀ (idx : Idx) (red : Bool) (x : Fin 8), dc (long idx red) (t x) = dc (short idx red) x := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma local_deg1 : ∀ (idx : Idx) (red : Bool) (z : Fin 16), 8 ≤ z.val → dc (long idx red) z = 2 := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma local_fix : ∀ (idx : Idx) (red : Bool) (x : Fin 8), dc (short idx red) x < 2 → g idx red x = t x := by decide

end PrismLocal

namespace PrismLocal
open SimpleGraph

def oldBase := EGraph ([(0,1),(2,3),(4,5),(6,7),(0,4),(1,5),(2,6),(3,7)] : List (Fin 8 × Fin 8))
def longBase := EGraph ([(0,4),(1,5),(2,6),(3,7),(0,8),(1,9),(2,10),(3,11),(4,12),(5,13),(6,14),(7,15),(8,9),(9,10),(10,11),(8,11),(12,13),(13,14),(14,15),(12,15),(8,12),(9,13),(10,14),(11,15)] : List (Fin 16 × Fin 16))
def match0 := EGraph ([(0,1),(2,3),(4,5),(6,7)] : List (Fin 8 × Fin 8))
def rungAt (idx : Idx) (x : Fin 4) : Bool := ((patterns.getD idx.val []).contains x)
def oldRed (idx : Idx) := EGraph (([(0,1),(2,3),(4,5),(6,7)] : List (Fin 8 × Fin 8)) ++
  ([(0,4),(1,5),(2,6),(3,7)] : List (Fin 8 × Fin 8)).filter (fun p => rungAt idx ⟨p.1.val%4,by omega⟩))
def oldBlue (idx : Idx) := EGraph (([(0,4),(1,5),(2,6),(3,7)] : List (Fin 8 × Fin 8)).filter (fun p => !rungAt idx ⟨p.1.val%4,by omega⟩))
instance : DecidableRel oldBase.Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)
instance : DecidableRel longBase.Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)
instance : DecidableRel match0.Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)
instance (idx : Idx) : DecidableRel (oldRed idx).Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)
instance (idx : Idx) : DecidableRel (oldBlue idx).Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)

def orig (idx : Idx) (red : Bool) := if red then oldRed idx else oldBlue idx
instance (idx : Idx) (red : Bool) : DecidableRel (orig idx red).Adj := by cases red <;> simp [orig] <;> infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma orig_blue_eq : ∀ idx : Idx, ∀ x y : Fin 8, (orig idx false).Adj x y ↔ (short idx false).Adj x y := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma orig_red_eq : ∀ idx : Idx, 2 ≤ idx.val → ∀ x y : Fin 8, (orig idx true).Adj x y ↔ (short idx true).Adj x y := by decide

lemma orig_blue_graph (idx : Idx) : orig idx false = short idx false := by ext x y; exact orig_blue_eq idx x y
lemma orig_red_graph (idx : Idx) (h : 2 ≤ idx.val) : orig idx true = short idx true := by ext x y; exact orig_red_eq idx h x y
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma orig_base : ∀ idx : Idx, ∀ x y : Fin 8, oldBase.Adj x y ↔ (orig idx true).Adj x y ∨ (orig idx false).Adj x y := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma long_base : ∀ idx : Idx, ∀ x y : Fin 16, longBase.Adj x y ↔ (long idx true).Adj x y ∨ (long idx false).Adj x y := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma long_disj : ∀ idx : Idx, ∀ x y : Fin 16, ¬ ((long idx true).Adj x y ∧ (long idx false).Adj x y) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma same_local_degree : ∀ idx : Idx, ∀ red : Bool, ∀ x : Fin 8, dc (orig idx red) x = dc (short idx red) x := by decide

lemma deg_orig_short (idx : Idx) (red : Bool) (x : Fin 8) : PrismGlue.deg (orig idx red) x = PrismGlue.deg (short idx red) x := by
  rw [deg_dc,deg_dc,same_local_degree]

lemma long_degree (idx : Idx) (red : Bool) (x : Fin 8) : PrismGlue.deg (long idx red) (t x) = PrismGlue.deg (orig idx red) x := by
  rw [deg_dc,deg_dc,local_deg0,same_local_degree]

lemma long_new_degree (idx : Idx) (red : Bool) (z : Fin 16) (h : ¬ ∃ x, t x = z) : PrismGlue.deg (long idx red) z = 2 := by
  rw [deg_dc]
  apply local_deg1
  by_contra hh
  have hlt : z.val < 8 := by omega
  exact h ⟨⟨z.val,hlt⟩,Fin.ext rfl⟩

lemma local_fix_deg (idx : Idx) (red : Bool) (x : Fin 8) (h : PrismGlue.deg (short idx red) x < 2) : g idx red x = t x := by
  apply local_fix
  rwa [deg_dc] at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma long_old_only : ∀ x y : Fin 8, longBase.Adj (t x) (t y) → oldBase.Adj x y := by decide

-- Locate the nine feasible rung choices without constructing a search over graphs.
lemma choose_idx : ∀ r : Fin 4 → Bool, ¬ (r 0 = true ∧ r 1 = true) → ¬ (r 2 = true ∧ r 3 = true) →
  ∃ idx : Idx, (∀ x, rungAt idx x = r x) ∧ idx ≠ 1 := by decide

lemma idx_zero_or_large : ∀ idx : Idx, idx ≠ 1 → idx = 0 ∨ 2 ≤ idx.val := by decide

end PrismLocal

namespace PrismLocal
open SimpleGraph

def lo (x : Fin 4) : Fin 8 := ⟨x.val,by omega⟩
def hi (x : Fin 4) : Fin 8 := ⟨x.val+4,by omega⟩
def rungAdj (x y : Fin 8) : Prop := x.val%4 = y.val%4 ∧ x ≠ y
instance : DecidableRel rungAdj := fun x y => inferInstanceAs (Decidable (x.val%4 = y.val%4 ∧ x ≠ y))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma old_formula : ∀ x y : Fin 8, oldBase.Adj x y ↔ match0.Adj x y ∨ rungAdj x y := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma rung_cases : ∀ x y : Fin 8, rungAdj x y → ∃ v : Fin 4,
    (x = lo v ∧ y = hi v) ∨ (x = hi v ∧ y = lo v) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma orig_formula : ∀ idx : Idx, ∀ red : Bool, ∀ x y : Fin 8,
    (orig idx red).Adj x y ↔ (red = true ∧ match0.Adj x y) ∨
      (rungAdj x y ∧ rungAt idx ⟨x.val%4,by omega⟩ = red) := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma orig_disj : ∀ idx : Idx, ∀ x y : Fin 8, ¬ ((orig idx true).Adj x y ∧ (orig idx false).Adj x y) := by decide

end PrismLocal
