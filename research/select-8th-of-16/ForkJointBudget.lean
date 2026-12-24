import WeightedCutBudget
namespace SelectionProjection
open Finset

/-- Correct joint constraint after a four-key tournament. With its
lower endpoint w made globally minimum and upper endpoint d globally
maximum, the two remaining marked keys b,r must satisfy the inclusive
bracketing condition OR r is the answer on any fully spent path.
Strict b<answer is NOT implicit in this theorem. -/
theorem Cut.fork_joint_budget {n m:ℕ} (C:Cut n m)
    (w d:Fin n) (a r fallback:Fin m)
    (hD:C.D={w}) (hU:C.U={d})
    (k budget:ℕ) (hk:1≤k) (hkm:k<1+m)
    (t:Tree n)
    (ht:selectsWithin t
      (fun i j=>(i=w∧j=C.embed a)∨(i=w∧j=C.embed r)∨(i=C.embed r∧j=d))
      k budget):
    ∃ u:Tree m,∀ v:Fin m→ℕ,Function.Injective v→
      rankCount v (u.run v)=k-1 ∧
      (u.trace v).length+
        (if v r<v (u.run v) ∨ (v (u.run v)<v a ∧ v (u.run v)<v r) then 1 else 0)≤budget := by
  classical
  let P:Fin n→Fin n→Prop:=fun i j=>(i=w∧j=C.embed a)∨(i=w∧j=C.embed r)∨(i=C.embed r∧j=d)
  let Q:Fin m→Fin m→Prop:=fun _ _=>False
  have hw:w∈C.D:=by simp [hD]
  have hd:d∈C.U:=by simp [hU]
  have hnD (i:Fin m):C.embed i≠w:=by
    intro h
    exact (C.some_outside (C.ret i)).1 (h.symm ▸ hw)
  have hnU (i:Fin m):C.embed i≠d:=by
    intro h
    exact (C.some_outside (C.ret i)).2 (h.symm ▸ hd)
  have hwnd:w≠d:=by
    intro h
    exact (Finset.disjoint_left.mp C.disjoint hw) (h.symm ▸ hd)
  let z:=C.extend (fun i=>i.val) (fun j=>j.val)
  have hz:Function.Injective z:=C.extend_injective (fun _ _ h=>Fin.ext h) (fun _ _ h=>Fin.ext h)
  have hzP:∀i j,P i j→z i<z j:=by
    intro i j h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C.D_below_keep _ _ hw (C.ret a)
    · exact C.D_below_keep _ _ hw (C.ret r)
    · exact C.keep_below_U _ _ (C.ret r) hd
  have hIdeal:∀i j,P i j→j∈C.D→i∈C.D:=by
    intro i j h hj
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact False.elim ((C.some_outside (C.ret a)).1 hj)
    · exact False.elim ((C.some_outside (C.ret r)).1 hj)
    · exact False.elim ((Finset.disjoint_left.mp C.disjoint hj) hd)
  have hFilter:∀i j,P i j→i∈C.U→j∈C.U:=by
    intro i j h hi
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact False.elim ((Finset.disjoint_left.mp C.disjoint hw) hi)
    · exact False.elim ((Finset.disjoint_left.mp C.disjoint hw) hi)
    · exact False.elim ((C.some_outside (C.ret r)).2 hi)
  have hQ:∀i j,P (C.embed i) (C.embed j)→Q i j:=by
    intro i j h
    rcases h with ⟨h,_⟩|⟨h,_⟩|⟨_,h⟩
    · exact False.elim (hnD i h)
    · exact False.elim (hnD i h)
    · exact False.elim (hnU j h)
  have hk0:C.D.card≤k:=by simpa [hD] using hk
  have hk1:k<C.D.card+m:=by simpa [hD] using hkm
  let u:=t.project C.keep fallback (C.fixed z)
  refine ⟨u,?_⟩
  intro v hv
  have h:=C.weighted_adversarial_projection P Q t z hz hzP hIdeal hFilter hQ k budget hk0 hk1 fallback ht v hv (by simp [Q])
  change rankCount v (u.run v)=k-C.D.card ∧
    (u.trace v).length+
      (lowerCharges P (C.extend z v) (C.embed (u.run v)) C.D).card+
      (upperCharges P (C.extend z v) (C.embed (u.run v)) C.U).card≤budget at h
  constructor
  · simpa [hD] using h.1
  · let L:=lowerCharges P (C.extend z v) (C.embed (u.run v)) C.D
    let U:=upperCharges P (C.extend z v) (C.embed (u.run v)) C.U
    have hc:=h.2
    change (u.trace v).length+L.card+U.card≤budget at hc
    by_cases hbad:v r<v (u.run v) ∨ (v (u.run v)<v a ∧ v (u.run v)<v r)
    · rw [if_pos hbad]
      rcases hbad with hLow|⟨hA,hR⟩
      · have hmem:d∈U:=by
          simp only [U,upperCharges,Finset.mem_filter]
          refine ⟨hd,?_⟩
          intro y hy
          rcases hy with ⟨_,he⟩|⟨_,he⟩|⟨rfl,_⟩
          · exact False.elim (hnU a he.symm)
          · exact False.elim (hnU r he.symm)
          · exact (C.keep_order z v _ _ _ _ (C.ret r) (C.ret (u.run v))).mpr hLow
        have hh:=Finset.card_pos.mpr ⟨d,hmem⟩
        omega
      · have hmem:w∈L:=by
          simp only [L,lowerCharges,Finset.mem_filter]
          refine ⟨hw,?_⟩
          intro y hy
          rcases hy with ⟨_,rfl⟩|⟨_,rfl⟩|⟨he,_⟩
          · exact (C.keep_order z v _ _ _ _ (C.ret (u.run v)) (C.ret a)).mpr hA
          · exact (C.keep_order z v _ _ _ _ (C.ret (u.run v)) (C.ret r)).mpr hR
          · exact False.elim (hnD r he.symm)
        have hh:=Finset.card_pos.mpr ⟨w,hmem⟩
        omega
    · rw [if_neg hbad]
      omega

#print axioms Cut.fork_joint_budget
end SelectionProjection
