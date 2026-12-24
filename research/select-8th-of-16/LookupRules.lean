import LookupReference
import PackedMaskRules
namespace SelectionProjection.Certificate
open Finset
def maskReverseRefCheckL {n : ℕ} (lookup : ClaimLookup) (P : Matrix n) (k b : ℕ)
    (R : GeneralRef) : Bool :=
  if hn : 0 < n then
    if R.reverse then decide (k < n) && maskRefCheckL lookup (dual P) (n-1-k) b (R.smallRef hn)
    else maskRefCheckL lookup P k b (R.smallRef hn)
  else false

theorem maskReverseRefCheckL_sound {n : ℕ} {lookup : ClaimLookup} {P : Matrix n}
    {k b : ℕ} {R : GeneralRef} (hp : LookupSound lookup)
    (h : maskReverseRefCheckL lookup P k b R = true) : Hard P k b := by
  unfold maskReverseRefCheckL at h
  split at h
  · rename_i hn
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact dual_sound h.1 (maskRefCheckL_sound lookup _ _ _ _ hp h.2)
    · exact maskRefCheckL_sound lookup _ _ _ _ hp h
  · contradiction

def maskGeneralRefCheckL {n : ℕ} (lookup : ClaimLookup) (P : Matrix n) (k b : ℕ)
    (R : GeneralRef) : Bool :=
  match R.cut with
  | none => maskReverseRefCheckL lookup P k b R
  | some C =>
    if hn : 0 < n then
      let K := C.unpack hn
      linearProjectionCheck P K k b R.charge &&
      maskReverseRefCheckL lookup (K.induced P) (k-(maskSet n C.d).card) (b-R.charge) R
    else false

theorem maskGeneralRefCheckL_sound {n : ℕ} {lookup : ClaimLookup} {P : Matrix n}
    {k b : ℕ} {R : GeneralRef} (hp : LookupSound lookup)
    (h : maskGeneralRefCheckL lookup P k b R = true) : Hard P k b := by
  unfold maskGeneralRefCheckL at h
  split at h
  · exact maskReverseRefCheckL_sound hp h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact linearProjectionCheck_sound h.1 (maskReverseRefCheckL_sound hp h.2)
    · contradiction




def maskBranchRefCheckL {n : ℕ} (lookup : ClaimLookup) (P : Matrix n)
    (x y : Fin n) (k b : ℕ) (R : GeneralRef) : Bool :=
  match R.cut with
  | none => maskReverseRefCheckL lookup (rawEdge P x y) k b R
  | some _ => maskGeneralRefCheckL lookup (addEdge P x y) k b R

theorem maskBranchRefCheckL_sound {n : ℕ} {lookup : ClaimLookup} {P : Matrix n}
    {x y : Fin n} {k b : ℕ} {R : GeneralRef}
    (hp : LookupSound lookup)
    (h : maskBranchRefCheckL lookup P x y k b R = true) : Hard (addEdge P x y) k b := by
  unfold maskBranchRefCheckL at h
  split at h
  · exact hardAddEdge_of_raw (maskReverseRefCheckL_sound hp h)
  · exact maskGeneralRefCheckL_sound hp h


def maskLocalCheckL {n : ℕ} (lookup : ClaimLookup) (P : Matrix n)
    (k b : ℕ) (i j : Fin n) (cuts : Array CutSpec) (r : CachedFirstRule) : Bool :=
  if hn : 0 < n then
    match r with
    | .direct side R => if side then maskBranchRefCheckL lookup P i j k (b-1) R else maskBranchRefCheckL lookup P j i k (b-1) R
    | .retained idx side R =>
      match cuts[idx]? with
      | none => false
      | some S =>
        let K := S.cut.unpack hn
        match K.keep i, K.keep j with
        | some u, some v =>
          let Q := K.induced P
          if side then maskBranchRefCheckL lookup Q u v (k-(maskSet n K.d).card) (b-S.charge-1) R
          else maskBranchRefCheckL lookup Q v u (k-(maskSet n K.d).card) (b-S.charge-1) R
        | _, _ => false
    | .extra idx R =>
      match cuts[idx]? with
      | none => false
      | some S =>
        let K := S.cut.unpack hn
        K.extraGuardB P i j &&
        maskGeneralRefCheckL lookup (K.induced P) (k-(maskSet n K.d).card) (b-S.charge-1) R
  else false

theorem maskLocalCheckL_sound {n : ℕ} {lookup : ClaimLookup} {P : Matrix n}
    {k b : ℕ} {i j : Fin n} {cuts : Array CutSpec} {r : CachedFirstRule}
    (hp : LookupSound lookup) (hne : i ≠ j)
    (hcuts : ∀ S ∈ cuts, linearCutSpecCheck P k b S = true)
    (h : maskLocalCheckL lookup P k b i j cuts r = true) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel P) k b := by
  by_cases hn : 0 < n
  · cases r <;> simp only [maskLocalCheckL,dif_pos hn] at h
    case direct side R =>
      intro a t ht
      have hc := selectsWithin_children (rel P) i j a t k b ht
      cases side
      · exact (noSelection_weaken (branch_le_addEdge P j i) (maskBranchRefCheckL_sound hp h)) ⟨t,hc.2⟩
      · exact (noSelection_weaken (branch_le_addEdge P i j) (maskBranchRefCheckL_sound hp h)) ⟨a,hc.1⟩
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
              apply maskBranchRefCheckL_sound hp
              simpa [K,hi,hj] using h
            · left
              apply maskBranchRefCheckL_sound hp
              simpa [K,hi,hj] using h
    case extra idx R =>
      split at h
      · contradiction
      · rename_i S he
        have hv := hcuts S (Array.mem_iff_getElem?.mpr ⟨idx,he⟩)
        simp only [linearCutSpecCheck,dif_pos hn] at hv
        let K := S.cut.unpack hn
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
        · exact maskGeneralRefCheckL_sound hp hr
  · simp [maskLocalCheckL,hn] at h

def maskClassFirstCheckL {n : ℕ} (lookup : ClaimLookup) (P : Matrix n)
    (k b : ℕ) (cuts : Array CutSpec) (reps : Array (Fin n × Fin n))
    (cls : Fin n → Fin n) (pick : Fin n → Fin n → ℕ) (choice : ℕ → CachedFirstRule) : Bool :=
  leafNoCheck P k &&
  allFin n (fun i => twinsB P i (cls i)) &&
  cuts.toList.all (linearCutSpecCheck P k (b+1)) &&
  (List.range reps.size).all (fun r =>
    match reps[r]? with
    | none => false
    | some (i,j) => decide (i ≠ j) && maskLocalCheckL lookup P k (b+1) i j cuts (choice r)) &&
  allFin n (fun i => allFin n (fun j =>
    if i == j || P i j || P j i then true else
      match reps[pick i j]? with
      | none => false
      | some (u,v) => (cls i == cls u) && (cls j == cls v)))

theorem maskClassFirstCheckL_sound {n : ℕ} {lookup : ClaimLookup} {P : Matrix n}
    {k b : ℕ} {cuts : Array CutSpec} {reps : Array (Fin n × Fin n)}
    {cls : Fin n → Fin n} {pick : Fin n → Fin n → ℕ} {choice : ℕ → CachedFirstRule}
    (hp : LookupSound lookup)
    (h : maskClassFirstCheckL lookup P k b cuts reps cls pick choice = true) : Hard P k (b+1) := by
  simp only [maskClassFirstCheckL,Bool.and_eq_true,List.all_eq_true,allFin_iff] at h
  obtain ⟨⟨⟨⟨hl,hclass⟩,hcuts⟩,hr⟩,hm⟩ := h
  have hc : ∀ S ∈ cuts, linearCutSpecCheck P k (b+1) S = true := by simpa using hcuts
  apply noSelection_of_forbidden_first (rel P) k b (leafNoCheck_sound hl)
  intro i j hne hij hji
  have h0 : P i j = false := by cases hh : P i j <;> simp_all [rel]
  have h1 : P j i = false := by cases hh : P j i <;> simp_all [rel]
  have hh := hm i j
  simp [hne,h0,h1] at hh
  cases he : reps[pick i j]? with
  | none => simp [he] at hh
  | some pair =>
    rcases pair with ⟨u,v⟩
    rw [he] at hh
    obtain ⟨hhp,hget⟩ := Array.getElem?_eq_some_iff.mp he
    have hrep := hr (pick i j) (List.mem_range.mpr hhp)
    rw [he] at hrep
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hrep hh
    have hi : Twins P i u := (twinsB_sound (hclass i)).trans
      (hh.1 ▸ (twinsB_sound (hclass u)).symm)
    have hj : Twins P j v := (twinsB_sound (hclass j)).trans
      (hh.2 ▸ (twinsB_sound (hclass v)).symm)
    exact twinPair_forbidden hne hrep.1 hi hj
      (maskLocalCheckL_sound hp hrep.1 hc hrep.2)



def packedOpeningCheckL {n : ℕ} (lookup : ClaimLookup) (P : Matrix n)
    (k b : ℕ) (R : GeneralRef) (data : List PackedOpeningStep) : Bool :=
  if hn : 0 < n then
    let empty : Matrix n := fun _ _ => false
    let steps := data.map (PackedOpeningStep.unpack hn)
    maskGeneralRefCheckL lookup empty k (b+steps.length) R &&
    openingCheck empty steps &&
    allFin n (fun i => allFin n (fun j => !P i j || applyOpening empty steps i j))
  else false

theorem packedOpeningCheckL_sound {n : ℕ} {lookup : ClaimLookup} {P : Matrix n}
    {k b : ℕ} {R : GeneralRef} {data : List PackedOpeningStep}
    (hp : LookupSound lookup)
    (h : packedOpeningCheckL lookup P k b R data = true) : Hard P k b := by
  by_cases hn : 0 < n
  · simp only [packedOpeningCheckL,dif_pos hn,Bool.and_eq_true,allFin_iff] at h
    let steps := data.map (PackedOpeningStep.unpack hn)
    let empty : Matrix n := fun _ _ => false
    have h0 : Hard empty k (b+steps.length) := maskGeneralRefCheckL_sound hp h.1.1
    have h1 : Hard (applyOpening empty steps) k b :=
      openingCheck_sound empty steps k b h.1.2 h0
    apply noSelection_weaken (Q:=rel (applyOpening empty steps)) _ h1
    intro i j hij
    have hh := h.2 i j
    change (!P i j || applyOpening empty steps i j) = true at hh
    change P i j = true at hij
    rw [hij] at hh
    exact hh
  · simp only [packedOpeningCheckL,dif_neg hn,Bool.false_eq_true] at h

end SelectionProjection.Certificate