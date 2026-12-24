import MinMaxOpening
import PairedTransfer
namespace SelectionProjection

/-- One forcing proof of the order obtained by deleting a maximal
key excludes its entire row of possible first comparisons. -/
theorem upper_forcing_row {n:ℕ} (P:LB.SPO (Fin (n+1))) (x:Fin (n+1))
    (hmax:∀ y,¬P.lt x y) (k b t:ℕ) (hk:k<n)
    (hforce:TransfersBudget (fun _ _ : Fin n=>False) (restrictKey P.lt x) t)
    (hHard:¬∃ u:Tree n,selectsWithin u (fun _ _=>False) k (b-1+t)) :
    ∀ i j:Fin (n+1),i≠j→(i=x∨j=x)→∀ a d:Tree (n+1),
      ¬selectsWithin (.cmp i j a d) P.lt k b := by
  classical
  intro i j hne hdel a d h
  obtain ⟨z,hz⟩:=LB.exists_linExt P
  let C:=deleteCut x false
  let Q:=restrictKey P.lt x
  have hIdeal:∀i j,P.lt i j→j∈C.D→i∈C.D:=by simp [C,deleteCut]
  have hFilter:∀i j,P.lt i j→i∈C.U→j∈C.U:=by
    intro i j hij hi
    have hix:i=x:=by simpa [C,deleteCut] using hi
    subst i
    exact False.elim (hmax j hij)
  have hDel:C.keep i=none∨C.keep j=none:=by
    rcases hdel with rfl|rfl <;> simp [C,deleteCut,deleteKeep_none]
  have hQ:∀i j,P.lt (C.embed i) (C.embed j)→Q i j:=fun _ _ h=>h
  have hkC:C.D.card≤k:=by simp [C,deleteCut]
  have hknC:k<C.D.card+n:=by simpa [C,deleteCut] using hk
  let p:Fin (n+1)×Fin (n+1):=if C.fixed z i j then (i,j) else (j,i)
  have hSkip:p.1∈C.D∨p.2∈C.U:=by
    rcases hdel with rfl|rfl <;> simp [p,C,deleteCut,Cut.fixed,hne,Ne.symm hne]
  have hn:0<n:=by omega
  let f:Fin n:=⟨0,hn⟩
  have hh:=C.fixed_extra_first P.lt Q a d i j hne z hz.1 hz.2 hIdeal hFilter hQ
    k b hkC hknC ∅ ∅ (by simp) (by simp) (by simp) (by simp)
    hDel p rfl hSkip (by simp) (by simp) f h
  exact hHard (hforce _ (b-1) _ (by simpa [C,deleteCut] using hh))

/-- The dual row theorem: eliminate all comparisons of a minimal
key using the forcing budget of the rank-one-smaller subproblem. -/
theorem lower_forcing_row {n:ℕ} (P:LB.SPO (Fin (n+1))) (x:Fin (n+1))
    (hmin:∀ y,¬P.lt y x) (k b t:ℕ) (hk:1≤k) (hkn:k<n+1)
    (hforce:TransfersBudget (fun _ _ : Fin n=>False) (restrictKey P.lt x) t)
    (hHard:¬∃ u:Tree n,selectsWithin u (fun _ _=>False) (k-1) (b-1+t)) :
    ∀ i j:Fin (n+1),i≠j→(i=x∨j=x)→∀ a d:Tree (n+1),
      ¬selectsWithin (.cmp i j a d) P.lt k b := by
  classical
  intro i j hne hdel a d h
  obtain ⟨z,hz⟩:=LB.exists_linExt P
  let C:=deleteCut x true
  let Q:=restrictKey P.lt x
  have hIdeal:∀i j,P.lt i j→j∈C.D→i∈C.D:=by
    intro i j hij hj
    have hjx:j=x:=by simpa [C,deleteCut] using hj
    subst j
    exact False.elim (hmin i hij)
  have hFilter:∀i j,P.lt i j→i∈C.U→j∈C.U:=by simp [C,deleteCut]
  have hDel:C.keep i=none∨C.keep j=none:=by
    rcases hdel with rfl|rfl <;> simp [C,deleteCut,deleteKeep_none]
  have hQ:∀i j,P.lt (C.embed i) (C.embed j)→Q i j:=fun _ _ h=>h
  have hkC:C.D.card≤k:=by simpa [C,deleteCut] using hk
  have hknC:k<C.D.card+n:=by simpa [C,deleteCut,Nat.add_comm] using hkn
  let p:Fin (n+1)×Fin (n+1):=if C.fixed z i j then (i,j) else (j,i)
  have hSkip:p.1∈C.D∨p.2∈C.U:=by
    rcases hdel with rfl|rfl <;> simp [p,C,deleteCut,Cut.fixed,hne,Ne.symm hne]
  have hn:0<n:=by omega
  let f:Fin n:=⟨0,hn⟩
  have hh:=C.fixed_extra_first P.lt Q a d i j hne z hz.1 hz.2 hIdeal hFilter hQ
    k b hkC hknC ∅ ∅ (by simp) (by simp) (by simp) (by simp)
    hDel p rfl hSkip (by simp) (by simp) f h
  exact hHard (hforce _ (b-1) _ (by simpa [C,deleteCut] using hh))

#print axioms upper_forcing_row
#print axioms lower_forcing_row
end SelectionProjection
