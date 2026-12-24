import SeedLedger
import PairedTransfer
namespace SelectionProjection.Certificate.WideGeneral

/-- Adjacent-rank transfer on two empty comparison relations. The
argument uses duality, hence only one of the two lower bounds is stored. -/
theorem wordAdjacentMedian {n k b : ℕ} (hn:2≤n) (hk:0<k) (hk2:k<n)
    (hs:n=2*k)
    (h:(⟨n,k-1,b,0⟩ : WordClaim).Sound) :
    (⟨n+1,k,b+2,0⟩ : WordClaim).Sound := by
  have h0 : ∀ i j : Fin n, wordMatrix n 0 i j=false := by
    intro i j
    simp [wordMatrix]
  have h1 : ∀ i j : Fin (n+1), wordMatrix (n+1) 0 i j=false := by
    intro i j
    simp [wordMatrix]
  have hl : ¬ ∃ t : Tree n, selectsWithin t (fun _ _=>False) (k-1) b :=
    noSelection_weaken (Q:=rel (wordMatrix n 0)) (fun _ _ h=>h.elim) h
  have hu : ¬ ∃ t : Tree n, selectsWithin t (fun _ _=>False) k b := by
    intro ht
    have hdual:= (rank_dual_iff (fun (_ _ : Fin n)=>False) k b (by omega)).mp ht
    have he:n-1-k=k-1:=by omega
    rw [he] at hdual
    exact hl hdual
  have hh := adjacent_rank_plus_two hn k (b+1) hk hk2 (by simpa using hl) (by simpa using hu)
  apply noSelection_weaken (Q:=fun _ _=>False) _ (by simpa using hh)
  intro i j hij
  have he : wordMatrix (n+1) 0 i j=true:=hij
  rw [h1 i j] at he
  contradiction
#print axioms wordAdjacentMedian
end SelectionProjection.Certificate.WideGeneral
