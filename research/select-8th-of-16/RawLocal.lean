import RawBranch
import CachedFirst
namespace SelectionProjection.Certificate

def linearCutSpecCheck {n : ℕ} (P : Matrix n) (k b : ℕ) (S : CutSpec) : Bool :=
  if hn : 0 < n then linearProjectionCheck P (S.cut.unpack hn) k b S.charge else false

def rawLocalCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n)
    (k b : ℕ) (i j : Fin n) (cuts : Array CutSpec) (r : CachedFirstRule) : Bool :=
  if hn : 0 < n then
    match r with
    | .direct side R => if side then rawBranchRefCheck prior P i j k (b-1) R else rawBranchRefCheck prior P j i k (b-1) R
    | .retained idx side R =>
      match cuts[idx]? with
      | none => false
      | some S =>
        let K := S.cut.unpack hn
        match K.keep i, K.keep j with
        | some u, some v =>
          let Q := K.induced P
          if side then rawBranchRefCheck prior Q u v (k-(maskSet n K.d).card) (b-S.charge-1) R
          else rawBranchRefCheck prior Q v u (k-(maskSet n K.d).card) (b-S.charge-1) R
        | _, _ => false
    | .extra idx R =>
      match cuts[idx]? with
      | none => false
      | some S =>
        let K := S.cut.unpack hn
        let p := if K.fixedB i j then (i,j) else (j,i)
        decide (K.keep i = none ∨ K.keep j = none) &&
        decide (p.1 ∈ maskSet n K.d ∨ p.2 ∈ maskSet n K.u) &&
        decide (¬(p.1 ∈ K.X P ∧ p.2 ∉ maskSet n K.u)) &&
        decide (¬(p.2 ∈ K.Y P ∧ p.1 ∉ maskSet n K.d)) &&
        linearGeneralRefCheck prior (K.induced P) (k-(maskSet n K.d).card) (b-S.charge-1) R
  else false

theorem rawLocalCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {i j : Fin n} {cuts : Array CutSpec} {r : CachedFirstRule}
    (hp : ∀ q ∈ prior, q.Sound) (hne : i ≠ j)
    (hcuts : ∀ S ∈ cuts, linearCutSpecCheck P k b S = true)
    (h : rawLocalCheck prior P k b i j cuts r = true) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel P) k b := by
  by_cases hn : 0 < n
  · cases r <;> simp only [rawLocalCheck,dif_pos hn] at h
    case direct side R =>
      intro a t ht
      have hc := selectsWithin_children (rel P) i j a t k b ht
      cases side
      · exact (noSelection_weaken (branch_le_addEdge P j i) (rawBranchRefCheck_sound hp h)) ⟨t,hc.2⟩
      · exact (noSelection_weaken (branch_le_addEdge P i j) (rawBranchRefCheck_sound hp h)) ⟨a,hc.1⟩
    case retained idx side R =>
      split at h
      · contradiction
      · rename_i S he
        have hv := hcuts S (Array.mem_iff_getElem?.mpr ⟨idx,he⟩)
        simp only [linearCutSpecCheck,dif_pos hn] at hv
        let K := S.cut.unpack hn
        cases hi : K.keep i with
        | none => simp [K,hi] at h
        | some u =>
          cases hj : K.keep j with
          | none => simp [K,hi,hj] at h
          | some v =>
            apply retainedCheck_sound (linearProjectionCheck_valid hv) hi hj
            cases side
            · right
              apply rawBranchRefCheck_sound hp
              simpa [K,hi,hj] using h
            · left
              apply rawBranchRefCheck_sound hp
              simpa [K,hi,hj] using h
    case extra idx R =>
      split at h
      · contradiction
      · rename_i S he
        have hv := hcuts S (Array.mem_iff_getElem?.mpr ⟨idx,he⟩)
        simp only [linearCutSpecCheck,dif_pos hn] at hv
        let K := S.cut.unpack hn
        let p := if K.fixedB i j then (i,j) else (j,i)
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨hDel,hS⟩,hX⟩,hY⟩,hr⟩ := h
        apply extraCheck_sound (linearProjectionCheck_valid hv) hne hDel p
        · intro hV
          dsimp [p]
          rw [K.fixedB_eq hV]
        · exact hS
        · exact hX
        · exact hY
        · exact linearGeneralRefCheck_sound hp hr
  · simp [rawLocalCheck,hn] at h
#print axioms rawLocalCheck_sound
end SelectionProjection.Certificate
