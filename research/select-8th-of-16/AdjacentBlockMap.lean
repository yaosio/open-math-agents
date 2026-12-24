import AdjacentBlockTransfer
import PairedTransfer
namespace SelectionProjection

noncomputable def mergeMap {n:ℕ} (y:Fin (n+1)) (a:Fin n):Fin (n+1)→Fin n :=
  letI : Nonempty (Fin n):=⟨a⟩
  fun i=>if i=y then a else Function.invFun y.succAbove i

def mergeSide {n:ℕ} (y:Fin (n+1)):Fin (n+1)→ℕ := fun i=>if i=y then 1 else 0

theorem mergeMap_keep {n:ℕ} (y:Fin (n+1)) (a i:Fin n):
    mergeMap y a (y.succAbove i)=i := by
  simp only [mergeMap,Fin.succAbove_ne,if_false]
  letI : Nonempty (Fin n):=⟨a⟩
  exact Function.leftInverse_invFun (Fin.succAbove_right_injective (p:=y)) i

theorem mergeMap_inj {n:ℕ} (y:Fin (n+1)) (a:Fin n) (i j:Fin (n+1)):
    mergeMap y a i=mergeMap y a j→mergeSide y i=mergeSide y j→i=j := by
  intro h hside
  by_cases hi:i=y
  · subst i
    by_cases hj:j=y
    · exact hj.symm
    · simp [mergeSide,hj] at hside
  · by_cases hj:j=y
    · subst j
      simp [mergeSide,hi] at hside
    · obtain ⟨u,rfl⟩:=Fin.exists_succAbove_eq (x:=i) (y:=y) hi
      obtain ⟨v,rfl⟩:=Fin.exists_succAbove_eq (x:=j) (y:=y) hj
      rw [mergeMap_keep,mergeMap_keep] at h
      rw [h]

theorem adjacent_pair_refutation {n k b:ℕ} (hn:3≤n+1)
    (hHard:∀ y:Fin (n+1),∀ a:Fin n,
      ¬∃ u:MergeTree (n+1) n,∀ w:Fin n→ℕ,Function.Injective w→
        rankCount (mergedValues (mergeMap y a) (mergeSide y) w) (u.run w)=k ∧ u.depth w≤b):
    ¬∃ t:Tree (n+1),selectsWithin t (fun _ _=>False) k (b+1) := by
  classical
  have hNil:MatchingPrefix (fun _ _:Fin (n+1)=>False) 0:=MatchingPrefix.nil
  apply refutation_step (fun _ _=>False) k b (fun e=>hNil.noLeaf hn k (b+1) e)
  intro x y hne _ _
  left
  rintro ⟨t,ht⟩
  obtain ⟨a,ha⟩:=Fin.exists_succAbove_eq (x:=x) (y:=y) hne
  have hT:selectsWithin t (fun i j=>i=y.succAbove a∧j=y) k b:=by
    intro v hv hp
    apply ht v hv
    intro i j hij
    have hh:i=x∧j=y:=by simpa [leftBranch] using hij
    exact hp i j ⟨hh.1.trans ha.symm,hh.2⟩
  have hs : ∀ i,mergeSide y i<2:=by intro i; by_cases h:i=y <;> simp [mergeSide,h]
  have hxy:mergeMap y a (y.succAbove a)=mergeMap y a y:=by
    rw [mergeMap_keep]
    simp [mergeMap]
  have hb:mergeSide y (y.succAbove a)<mergeSide y y:=by simp [mergeSide,Fin.succAbove_ne]
  exact hHard y a (adjacent_block_transfer (mergeMap y a) (mergeSide y) hs
    (mergeMap_inj y a) (y.succAbove a) y hxy hb t hT)

#print axioms adjacent_pair_refutation
end SelectionProjection
