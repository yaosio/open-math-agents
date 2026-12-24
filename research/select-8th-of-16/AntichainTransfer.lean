import MatchingRemoval
namespace SelectionProjection

/-- Adding an unrestricted key increases the lower bound by at least one
when the key is adversarially made largest. -/
theorem antichain_add_max {n k b : ℕ} (hk : k<n)
    (h : ¬ ∃ t : Tree n, selectsWithin t (fun _ _=>False) k b) :
    ¬ ∃ t : Tree (n+1), selectsWithin t (fun _ _=>False) k (b+1) := by
  let x := Fin.last n
  let C := deleteCut x false
  let f : Fin n := ⟨0,by omega⟩
  rintro ⟨t,ht⟩
  apply h
  have hproj := C.adversarial_projection (fun _ _=>False) (fun _ _=>False) t
    (fun i=>i.val) Fin.val_injective (by simp) (by simp) (by simp) (by simp)
    k (b+1) (by simp [C,deleteCut]) (by simpa [C,deleteCut] using hk)
    ∅ C.U (by simp) (by simp) (by simp) (by simp) f ht
  exact ⟨_,by simpa [C,deleteCut] using hproj⟩

/-- The shifted-rank analogue when the new key is adversarially smallest. -/
theorem antichain_add_min {n k b : ℕ} (hk : k<n)
    (h : ¬ ∃ t : Tree n, selectsWithin t (fun _ _=>False) k b) :
    ¬ ∃ t : Tree (n+1), selectsWithin t (fun _ _=>False) (k+1) (b+1) := by
  let x := Fin.last n
  let C := deleteCut x true
  let f : Fin n := ⟨0,by omega⟩
  rintro ⟨t,ht⟩
  apply h
  have hproj := C.adversarial_projection (fun _ _=>False) (fun _ _=>False) t
    (fun i=>i.val) Fin.val_injective (by simp) (by simp) (by simp) (by simp)
    (k+1) (b+1) (by simp [C,deleteCut]) (by simp [C,deleteCut];omega)
    C.D ∅ (by simp) (by simp) (by simp) (by simp) f ht
  exact ⟨_,by simpa [C,deleteCut] using hproj⟩

#print axioms antichain_add_max
#print axioms antichain_add_min
end SelectionProjection
