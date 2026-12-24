import CachedNatCut
namespace SelectionProjection.Certificate

def cachedNatLocalCheckL {n : ℕ} (lookup : ClaimLookup) (P : Array ℕ)
    (k b : ℕ) (i j : Fin n) (cuts : Array CachedNatCut) (r : CachedFirstRule) : Bool :=
  if hn : 0<n then
    match r with
    | .direct side R =>
      if side then natBranchRefCheckL lookup P i j k (b-1) R
      else natBranchRefCheckL lookup P j i k (b-1) R
    | .retained idx side R =>
      match cuts[idx]? with
      | none => false
      | some S =>
        let K := S.spec.cut.unpack hn
        match K.keep i,K.keep j with
        | some u,some v =>
          let Q := S.rows
          if side then natBranchRefCheckL lookup Q u v (k-(maskSet n K.d).card) (b-S.spec.charge-1) R
          else natBranchRefCheckL lookup Q v u (k-(maskSet n K.d).card) (b-S.spec.charge-1) R
        | _,_ => false
    | .extra idx R =>
      match cuts[idx]? with
      | none => false
      | some S =>
        let K := S.spec.cut.unpack hn
        K.extraGuardB (decode n P) i j &&
        natGeneralRefCheckL lookup S.spec.cut.m (S.rows)
          (k-(maskSet n K.d).card) (b-S.spec.charge-1) R
  else false

theorem cachedNatLocalCheckL_sound {n : ℕ} {lookup : ClaimLookup} {P : Array ℕ}
    {k b : ℕ} {i j : Fin n} {cuts : Array CachedNatCut} {r : CachedFirstRule}
    (hp : LookupSound lookup) (hne : i≠j)
    (hcuts : ∀ S ∈ cuts, cachedNatCutCheck n P k b S = true)
    (h : cachedNatLocalCheckL lookup P k b i j cuts r = true) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel (decode n P)) k b := by
  by_cases hn : 0<n
  · cases r <;> simp only [cachedNatLocalCheckL,dif_pos hn] at h
    case direct side R =>
      intro a t ht
      have hc := selectsWithin_children (rel (decode n P)) i j a t k b ht
      cases side
      · exact (noSelection_weaken (branch_le_addEdge (decode n P) j i)
          (natBranchRefCheckL_sound hp h)) ⟨t,hc.2⟩
      · exact (noSelection_weaken (branch_le_addEdge (decode n P) i j)
          (natBranchRefCheckL_sound hp h)) ⟨a,hc.1⟩
    case retained idx side R =>
      split at h
      · contradiction
      · rename_i S he
        obtain ⟨hv,hrows⟩ := cachedNatCutCheck_sound hn (hcuts S (Array.mem_iff_getElem?.mpr ⟨idx,he⟩))
        simp only [linearCutSpecCheck,dif_pos hn] at hv
        let K := S.spec.cut.unpack hn
        cases hi : K.keep i with
        | none => simp [K,hi] at h
        | some u =>
          cases hj : K.keep j with
          | none => simp [K,hi,hj] at h
          | some v =>
            apply retainedCheck_sound (linearProjectionCheck_valid hv) hi hj
            cases side
            · right
              have hh : natBranchRefCheckL lookup (S.rows)
                  v u (k-(maskSet n K.d).card) (b-S.spec.charge-1) R = true := by simpa [K,hi,hj] using h
              have hs := natBranchRefCheckL_sound hp hh
              rw [hrows] at hs
              exact hs
            · left
              have hh : natBranchRefCheckL lookup (S.rows)
                  u v (k-(maskSet n K.d).card) (b-S.spec.charge-1) R = true := by simpa [K,hi,hj] using h
              have hs := natBranchRefCheckL_sound hp hh
              rw [hrows] at hs
              exact hs
    case extra idx R =>
      split at h
      · contradiction
      · rename_i S he
        obtain ⟨hv,hrows⟩ := cachedNatCutCheck_sound hn (hcuts S (Array.mem_iff_getElem?.mpr ⟨idx,he⟩))
        simp only [linearCutSpecCheck,dif_pos hn] at hv
        let K := S.spec.cut.unpack hn
        let p := if K.fixedB i j then (i,j) else (j,i)
        simp only [CutData.extraGuardB_eq,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨hDel,hS⟩,hX⟩,hY⟩,hr⟩ := h
        apply extraCheck_sound (linearProjectionCheck_valid hv) hne hDel p
        · intro hV
          dsimp [p]
          rw [K.fixedB_eq hV]
        · exact hS
        · exact hX
        · exact hY
        · have hs := natGeneralRefCheckL_sound hp hr
          rw [hrows] at hs
          exact hs
  · simp [cachedNatLocalCheckL,hn] at h

#print axioms cachedNatLocalCheckL_sound
end SelectionProjection.Certificate
