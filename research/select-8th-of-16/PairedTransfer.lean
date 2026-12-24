import MatchingRemoval
import LB.Tree
import RefutationStep
namespace SelectionProjection
open Finset

def MatchingPrefix.spo {n t : ℕ} {P : Fin n → Fin n → Prop}
    (h : MatchingPrefix P t) : LB.SPO (Fin n) where
  lt := P
  irrefl := h.irrefl
  trans a b := False.elim (h.noChain _ _ _ a b)

theorem MatchingPrefix.noLeaf {n t : ℕ} {P : Fin n → Fin n → Prop}
    (h : MatchingPrefix P t) (hn : 3 ≤ n) (k b : ℕ) (e : Fin n) :
    ¬ selectsWithin (.leaf e) P k b := by
  intro hs
  have hc : LB.Correct h.spo (k+1) (.leaf e) := by
    intro v hv
    have hh := (hs v hv.1 hv.2).1
    simp only [LB.CTree.eval,Nat.add_sub_cancel]
    change (Finset.univ.filter fun u : Fin n => v u < v e).card = k at hh ⊢
    convert hh using 1
  have hh := LB.solved_of_correct_leaf hc
  have hs' : 1 < ((Finset.univ : Finset (Fin n)).erase e).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
    omega
  obtain ⟨a,ha,c,hc',hac⟩ := Finset.one_lt_card.mp hs'
  have ha' : a ≠ e := (Finset.mem_erase.mp ha).1
  have hc'' : c ≠ e := (Finset.mem_erase.mp hc').1
  exact hac (h.uniqueNeighbor e a c (hh.1 a ha').symm (hh.1 c hc'').symm)

theorem MatchingPrefix.extremeRole {n t : ℕ} {P : Fin n → Fin n → Prop}
    (h : MatchingPrefix P t) (x : Fin n) (hp : paired P x) :
    (∀ y, ¬P x y) ∨ (∀ y, ¬P y x) := by
  obtain ⟨a,ha|ha⟩ := hp
  · right
    intro y hy
    exact h.noChain y x a hy ha
  · left
    intro y hy
    exact h.noChain a x y ha hy

/-- In a tight comparison budget, any first move involving an endpoint
of an existing disjoint pair wastes a comparison after deleting it as
the appropriate extreme. Both smaller ranks need a lower bound B. -/
theorem paired_first_forbidden {n t : ℕ} {P : Fin (n+1) → Fin (n+1) → Prop}
    (h : MatchingPrefix P t) (k b B : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (hb : 0 < b) (ht : b+t=B+1)
    (hL : ¬ ∃ u : Tree n, selectsWithin u (fun _ _=>False) (k-1) (B-1))
    (hU : ¬ ∃ u : Tree n, selectsWithin u (fun _ _=>False) k (B-1))
    (i j x : Fin (n+1)) (hne : i ≠ j) (hx : x=i ∨ x=j) (hp : paired P x)
    (a d : Tree (n+1)) :
    ¬ selectsWithin (.cmp i j a d) P k b := by
  classical
  obtain ⟨s,hs,hst,_⟩ := h.restrictKey x
  have hst' := hst hp
  have hB : 0 < B := by omega
  have hsum : b-1+s = B-1 := by omega
  obtain ⟨z,hz⟩ := LB.exists_linExt h.spo
  let f : Fin n := ⟨0, by omega⟩
  rcases h.extremeRole x hp with hmax|hmin
  · let C := deleteCut x false
    have hIdeal : ∀ i j, P i j → j ∈ C.D → i ∈ C.D := by simp [C,deleteCut]
    have hFilter : ∀ i j, P i j → i ∈ C.U → j ∈ C.U := by
      intro i j hij hi
      have he : i=x := by simpa [C,deleteCut] using hi
      subst i
      exact False.elim (hmax j hij)
    have hDel : C.keep i=none ∨ C.keep j=none := by
      rcases hx with rfl|rfl <;> simp [C,deleteCut,deleteKeep_none]
    let Q := restrictKey P x
    have hQ : ∀ i j, P (C.embed i) (C.embed j) → Q i j := fun _ _ h => h
    have hkC : C.D.card ≤ k := by simp [C,deleteCut]
    have hknC : k < C.D.card+n := by simpa [C,deleteCut] using hkn
    let p : Fin (n+1) × Fin (n+1) := if C.fixed z i j then (i,j) else (j,i)
    have hSkip : p.1 ∈ C.D ∨ p.2 ∈ C.U := by
      rcases hx with rfl|rfl
      · simp [p,C,deleteCut,Cut.fixed,hne,Ne.symm hne]
      · simp [p,C,deleteCut,Cut.fixed,hne,Ne.symm hne]
    have hHard : ¬ ∃ u : Tree n, selectsWithin u (fun _ _=>False) (k-C.D.card) ((b-1)+s) := by
      simpa [C,deleteCut,hsum] using hU
    exact C.matching_fixed_query_forbidden P Q a d i j hne z hz.1 hz.2
      hIdeal hFilter hQ k b s hkC hknC hDel p rfl hSkip f hs hHard
  · let C := deleteCut x true
    have hIdeal : ∀ i j, P i j → j ∈ C.D → i ∈ C.D := by
      intro i j hij hj
      have he : j=x := by simpa [C,deleteCut] using hj
      subst j
      exact False.elim (hmin i hij)
    have hFilter : ∀ i j, P i j → i ∈ C.U → j ∈ C.U := by simp [C,deleteCut]
    have hDel : C.keep i=none ∨ C.keep j=none := by
      rcases hx with rfl|rfl <;> simp [C,deleteCut,deleteKeep_none]
    let Q := restrictKey P x
    have hQ : ∀ i j, P (C.embed i) (C.embed j) → Q i j := fun _ _ h => h
    have hkC : C.D.card ≤ k := by simpa [C,deleteCut] using hk
    have hknC : k < C.D.card+n := by simp [C,deleteCut];omega
    let p : Fin (n+1) × Fin (n+1) := if C.fixed z i j then (i,j) else (j,i)
    have hSkip : p.1 ∈ C.D ∨ p.2 ∈ C.U := by
      rcases hx with rfl|rfl
      · simp [p,C,deleteCut,Cut.fixed,hne,Ne.symm hne]
      · simp [p,C,deleteCut,Cut.fixed,hne,Ne.symm hne]
    have hHard : ¬ ∃ u : Tree n, selectsWithin u (fun _ _=>False) (k-C.D.card) ((b-1)+s) := by
      simpa [C,deleteCut,hsum] using hL
    exact C.matching_fixed_query_forbidden P Q a d i j hne z hz.1 hz.2
      hIdeal hFilter hQ k b s hkC hknC hDel p rfl hSkip f hs hHard

/-- A two-comparison transfer from adjacent ranks of n keys to the
intermediate rank of n+1 keys. In particular, an even median bound B
forces the odd median of one more key to require at least B+2. -/
theorem adjacent_rank_plus_two {n : ℕ} (hn : 2 ≤ n) (k B : ℕ)
    (hk : 1 ≤ k) (hkn : k < n)
    (hL : ¬ ∃ t : Tree n, selectsWithin t (fun _ _=>False) (k-1) (B-1))
    (hU : ¬ ∃ t : Tree n, selectsWithin t (fun _ _=>False) k (B-1)) :
    ¬ ∃ t : Tree (n+1), selectsWithin t (fun _ _=>False) k (B+1) := by
  have claim : ∀ b t (P : Fin (n+1) → Fin (n+1) → Prop),
      MatchingPrefix P t → b+t=B+1 →
      ¬ ∃ a : Tree (n+1), selectsWithin a P k b := by
    intro b
    induction b with
    | zero =>
      intro t P h ht
      rintro ⟨a,ha⟩
      cases a with
      | leaf e => exact h.noLeaf (by omega) k 0 e ha
      | cmp i j a d =>
        obtain ⟨z,hz⟩ := LB.exists_linExt h.spo
        have hh := (ha z hz.1 hz.2).2
        simp [Tree.trace] at hh
    | succ b ih =>
      intro t P h ht
      apply noSelection_of_forbidden_first P k b (h.noLeaf (by omega) k (b+1))
      intro i j hne hij hji a d
      rcases paired_or_isolated P i with hp|hi
      · exact paired_first_forbidden h k (b+1) B hk hkn (by omega) ht hL hU
          i j i hne (Or.inl rfl) hp a d
      · rcases paired_or_isolated P j with hp|hj
        · exact paired_first_forbidden h k (b+1) B hk hkn (by omega) ht hL hU
            i j j hne (Or.inr rfl) hp a d
        · intro ht'
          have hc := selectsWithin_children P i j a d k (b+1) ht'
          have hp := MatchingPrefix.pair h i j hne hi hj
          have hh := ih (t+1) (leftBranch P i j) hp (by omega)
          apply hh
          exact ⟨a, selectsWithin_strengthen (P:=constrain P i j) (Q:=leftBranch P i j) (fun _ _ h => h) hc.1⟩
  exact claim (B+1) 0 (fun _ _=>False) MatchingPrefix.nil (by omega)

#print axioms adjacent_rank_plus_two
end SelectionProjection
