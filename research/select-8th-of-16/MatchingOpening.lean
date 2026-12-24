import SymmetricOpening
import AdditionalProjection
namespace SelectionProjection

/-- A comparison of two hitherto untouched keys has symmetric outcomes,
even in a nonempty known partial order. -/
theorem singleton_pair_transfer {n:ℕ} (P:Fin n→Fin n→Prop) (x y:Fin n)
    (hne:x≠y)
    (hx:∀a,¬P x a∧¬P a x) (hy:∀a,¬P y a∧¬P a y)
    (k b:ℕ) (hHard:¬∃t:Tree n,selectsWithin t P k (b+1)):
    ¬∃t:Tree n,selectsWithin t (leftBranch P x y) k b := by
  classical
  apply symmetric_opening_lower P (leftBranch P x y) (leftBranch P y x)
    x y hne (Equiv.swap x y) k b _ _ _ hHard
  · intro i j h
    rcases h with hP|⟨rfl,rfl⟩
    · have hix:i≠x:=fun he=> (hx j).1 (he ▸ hP)
      have hiy:i≠y:=fun he=> (hy j).1 (he ▸ hP)
      have hjx:j≠x:=fun he=> (hx i).2 (he ▸ hP)
      have hjy:j≠y:=fun he=> (hy i).2 (he ▸ hP)
      exact Or.inl (by simpa [Equiv.swap_apply_of_ne_of_ne hix hiy,Equiv.swap_apply_of_ne_of_ne hjx hjy] using hP)
    · exact Or.inr ⟨Equiv.swap_apply_left _ _,Equiv.swap_apply_right _ _⟩
  · intro v hP hxy i j hij
    rcases hij with hij|⟨rfl,rfl⟩
    · exact hP _ _ hij
    · exact hxy
  · intro v hP hxy i j hij
    rcases hij with hij|⟨rfl,rfl⟩
    · exact hP _ _ hij
    · exact hxy

/-- An outcome-independent prefix consisting of disjoint pairs, in
arbitrary size. Each step compares two isolated keys. -/
inductive MatchingPrefix {n:ℕ} : (Fin n→Fin n→Prop)→ℕ→Prop
  | nil:MatchingPrefix (fun _ _=>False) 0
  | pair {P:Fin n→Fin n→Prop} {t:ℕ} (h:MatchingPrefix P t)
      (x y:Fin n) (hne:x≠y)
      (hx:∀a,¬P x a∧¬P a x) (hy:∀a,¬P y a∧¬P a y):
      MatchingPrefix (leftBranch P x y) (t+1)

theorem matching_prefix_hard {n:ℕ} {P:Fin n→Fin n→Prop} {t:ℕ}
    (h:MatchingPrefix P t) (k b:ℕ)
    (hHard:¬∃a:Tree n,selectsWithin a (fun _ _=>False) k (b+t)):
    ¬∃a:Tree n,selectsWithin a P k b:=by
  induction h generalizing b with
  | nil => simpa using hHard
  | @pair P t h x y hne hx hy ih =>
    apply singleton_pair_transfer P x y hne hx hy k b
    apply ih (b+1)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hHard

#print axioms matching_prefix_hard
end SelectionProjection

namespace SelectionProjection

/-- When a fixed first query is skipped and its projected state is a
matching opening, the parent budget must cover both the known smaller
antichain lower bound (minus matching prefix) and this extra query.
In particular, forcing a previously compared paired maximum makes a
second query involving that maximum impossible in a tight algorithm. -/
theorem Cut.matching_fixed_query_forbidden {n m:ℕ} (C:Cut n m)
    (P:Fin n→Fin n→Prop) (Q:Fin m→Fin m→Prop) (a d:Tree n)
    (i j:Fin n) (hne:i≠j) (z:Fin n→ℕ) (hz:Function.Injective z)
    (hzP:∀x y,P x y→z x<z y)
    (hIdeal:∀x y,P x y→y∈C.D→x∈C.D)
    (hFilter:∀x y,P x y→x∈C.U→y∈C.U)
    (hQ:∀x y,P (C.embed x) (C.embed y)→Q x y)
    (k b t:ℕ) (hk:C.D.card≤k) (hk':k<C.D.card+m)
    (hDel:C.keep i=none∨C.keep j=none)
    (p:Fin n×Fin n) (hp:p=if C.fixed z i j then (i,j) else (j,i))
    (hSkip:p.1∈C.D∨p.2∈C.U)
    (fallback:Fin m) (hMatch:MatchingPrefix Q t)
    (hHard:¬∃u:Tree m,selectsWithin u (fun _ _=>False) (k-C.D.card) ((b-1)+t)):
    ¬selectsWithin (.cmp i j a d) P k b := by
  intro hT
  apply matching_prefix_hard hMatch (k-C.D.card) (b-1) hHard
  have h:=C.fixed_extra_first P Q a d i j hne z hz hzP hIdeal hFilter hQ k b hk hk'
    ∅ ∅ (by simp) (by simp) (by simp) (by simp) hDel p hp hSkip (by simp) (by simp) fallback hT
  exact ⟨_,by simpa using h⟩

/-- A comparison from a hard state has at least one hard outcome.
This is the logical Bellman lower-bound transfer, not a leaf count. -/
theorem one_hard_branch {n:ℕ} (P:Fin n→Fin n→Prop) (x y:Fin n) (hne:x≠y)
    (k b:ℕ) (hHard:¬∃t:Tree n,selectsWithin t P k (b+1)):
    (¬∃t:Tree n,selectsWithin t (leftBranch P x y) k b) ∨
    (¬∃t:Tree n,selectsWithin t (leftBranch P y x) k b):=by
  classical
  by_contra! h
  obtain ⟨a,ha⟩:=h.1
  obtain ⟨d,hd⟩:=h.2
  exact hHard ⟨.cmp x y a d,selectsWithin_join P x y hne a d k b ha hd⟩

/-- Grouped hard outcomes: all projected candidate states in a group
have equivalent left outcomes and equivalent right outcomes, witnessed
here by existence-preserving transfers. Then one orientation is hard
for the whole group simultaneously. The orientation need not be known
in advance. The source/target sizes may vary. -/
theorem grouped_hard_branch {n:ℕ} {ι:Type} (P:Fin n→Fin n→Prop)
    (x y:Fin n) (hne:x≠y) (k b:ℕ)
    (m:ι→ℕ) (rank:ι→ℕ)
    (A B:(s:ι)→Fin (m s)→Fin (m s)→Prop)
    (hA:∀s,(∃t:Tree (m s),selectsWithin t (A s) (rank s) b)→
      ∃t:Tree n,selectsWithin t (leftBranch P x y) k b)
    (hB:∀s,(∃t:Tree (m s),selectsWithin t (B s) (rank s) b)→
      ∃t:Tree n,selectsWithin t (leftBranch P y x) k b)
    (hHard:¬∃t:Tree n,selectsWithin t P k (b+1)):
    (∀s,¬∃t:Tree (m s),selectsWithin t (A s) (rank s) b) ∨
    (∀s,¬∃t:Tree (m s),selectsWithin t (B s) (rank s) b):=by
  rcases one_hard_branch P x y hne k b hHard with hL|hR
  · exact Or.inl (fun s h=>hL (hA s h))
  · exact Or.inr (fun s h=>hR (hB s h))

#print axioms Cut.matching_fixed_query_forbidden
#print axioms grouped_hard_branch
end SelectionProjection
