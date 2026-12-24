import ProjectionExtension
namespace SelectionProjection
open Finset

/-- A comparison algorithm whose query domain and output domain differ:
one merged key can correspond to two different original answer labels. -/
inductive MergeTree (n m:ℕ) where
  | leaf : Fin n → MergeTree n m
  | cmp : Fin m → Fin m → MergeTree n m → MergeTree n m → MergeTree n m

def MergeTree.run {n m:ℕ} (w:Fin m→ℕ):MergeTree n m→Fin n
  | .leaf a=>a
  | .cmp i j l r=>if w i<w j then l.run w else r.run w

def MergeTree.depth {n m:ℕ} (w:Fin m→ℕ):MergeTree n m→ℕ
  | .leaf _=>0
  | .cmp i j l r=>1+(if w i<w j then l.depth w else r.depth w)

def mergedValues {n m:ℕ} (f:Fin n→Fin m) (side:Fin n→ℕ)
    (w:Fin m→ℕ) (i:Fin n):ℕ := 2*w (f i)+side i

theorem mergedValues_injective {n m:ℕ} (f:Fin n→Fin m) (side:Fin n→ℕ)
    (hs:∀i,side i<2)
    (hf:∀i j,f i=f j→side i=side j→i=j)
    (w:Fin m→ℕ) (hw:Function.Injective w):
    Function.Injective (mergedValues f side w) := by
  intro i j h
  have hi:=hs i
  have hj:=hs j
  dsimp [mergedValues] at h
  have he:w (f i)=w (f j):=by omega
  apply hf i j (hw he)
  omega

theorem mergedValues_lt {n m:ℕ} (f:Fin n→Fin m) (side:Fin n→ℕ)
    (hs:∀i,side i<2) (w:Fin m→ℕ) (hw:Function.Injective w) (i j:Fin n):
    mergedValues f side w i<mergedValues f side w j ↔
      if f i=f j then side i<side j else w (f i)<w (f j) := by
  have hi:=hs i
  have hj:=hs j
  by_cases h:f i=f j
  · simp [h,mergedValues]
  · have hn:w (f i)≠w (f j):=fun e=>h (hw e)
    simp only [h,if_false,mergedValues]
    omega

def Tree.merge {n m:ℕ} (f:Fin n→Fin m) (side:Fin n→ℕ):Tree n→MergeTree n m
  | .leaf e=>.leaf e
  | .cmp i j l r=>if f i=f j then
      if side i<side j then l.merge f side else r.merge f side
    else .cmp (f i) (f j) (l.merge f side) (r.merge f side)

theorem Tree.merge_simulates {n m:ℕ} (f:Fin n→Fin m) (side:Fin n→ℕ)
    (hs:∀i,side i<2) (w:Fin m→ℕ) (hw:Function.Injective w) (t:Tree n):
    (t.merge f side).run w=t.run (mergedValues f side w) ∧
    (t.merge f side).depth w≤(t.trace (mergedValues f side w)).length := by
  induction t with
  | leaf e=>simp [Tree.merge,MergeTree.run,MergeTree.depth,Tree.run,Tree.trace]
  | cmp i j l r hl hr=>
    have hlt:=mergedValues_lt f side hs w hw i j
    by_cases h:f i=f j
    · simp only [h,if_true] at hlt
      by_cases hside:side i<side j
      · have hV:=hlt.mpr hside
        simp [Tree.merge,h,hside,Tree.run,Tree.trace,hV,hl.1, Nat.le_trans hl.2 (Nat.le_succ _)]
      · have hV : ¬ mergedValues f side w i < mergedValues f side w j := fun e=>hside (hlt.mp e)
        simp [Tree.merge,h,hside,Tree.run,Tree.trace,hV,hr.1, Nat.le_trans hr.2 (Nat.le_succ _)]
    · simp only [h,if_false] at hlt
      by_cases hside:w (f i)<w (f j)
      · have hV:=hlt.mpr hside
        simp [Tree.merge,h,MergeTree.run,MergeTree.depth,hside,Tree.run,Tree.trace,hV,hl.1] <;> omega
      · have hV : ¬ mergedValues f side w i < mergedValues f side w j := fun e=>hside (hlt.mp e)
        simp [Tree.merge,h,MergeTree.run,MergeTree.depth,hside,Tree.run,Tree.trace,hV,hr.1] <;> omega

/-- General adjacent-block transfer. All comparisons within a block
are resolved without querying the smaller input; ordinary comparisons
are simulated faithfully. The output retains the unmerged key label. -/
theorem adjacent_block_transfer {n m k b:ℕ} (f:Fin n→Fin m) (side:Fin n→ℕ)
    (hs:∀i,side i<2)
    (hf:∀i j,f i=f j→side i=side j→i=j)
    (x y:Fin n) (hxy:f x=f y) (hside:side x<side y)
    (t:Tree n) (ht:selectsWithin t (fun i j=>i=x∧j=y) k b):
    ∃ u:MergeTree n m,∀ w:Fin m→ℕ,Function.Injective w→
      rankCount (mergedValues f side w) (u.run w)=k ∧ u.depth w≤b := by
  refine ⟨t.merge f side,?_⟩
  intro w hw
  have hi:=mergedValues_injective f side hs hf w hw
  have hP:∀ i j,(i=x∧j=y)→mergedValues f side w i<mergedValues f side w j := by
    rintro i j ⟨rfl,rfl⟩
    unfold mergedValues
    rw [hxy]
    omega
  have h:=ht (mergedValues f side w) hi hP
  have hsim:=Tree.merge_simulates f side hs w hw t
  constructor
  · rw [hsim.1]
    exact h.1
  · exact hsim.2.trans h.2

#print axioms adjacent_block_transfer
end SelectionProjection
