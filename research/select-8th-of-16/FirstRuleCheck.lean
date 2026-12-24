import TwinGeneralCheck
import TightCheck
namespace SelectionProjection.Certificate

def CutData.fixedB {n m : ℕ} (C : CutData n m) (i j : Fin n) : Bool :=
  if C.d.testBit i.val then
    if C.d.testBit j.val then decide (C.z i < C.z j) else true
  else if C.u.testBit i.val then
    if C.u.testBit j.val then decide (C.z i < C.z j) else false
  else if C.d.testBit j.val then false else true

theorem CutData.fixedB_eq {n m : ℕ} (C : CutData n m) (h : C.valid) (i j : Fin n) :
    C.fixedB i j = (C.toCut h).fixed (fun x => (C.z x).val) i j := by
  simp only [CutData.fixedB,Cut.fixed,CutData.toCut,maskSet,Finset.mem_filter,Finset.mem_univ,true_and]
  cases C.d.testBit i.val <;> cases C.d.testBit j.val <;>
    cases C.u.testBit i.val <;> cases C.u.testBit j.val <;> rfl

inductive FirstRule where
  | direct (side : Bool) (R : GeneralRef)
  | retained (C : PackedCut) (c : ℕ) (side : Bool) (R : GeneralRef)
  | extra (C : PackedCut) (c : ℕ) (R : GeneralRef)
  deriving Inhabited

def firstRuleCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n)
    (k b : ℕ) (i j : Fin n) (r : FirstRule) : Bool :=
  if hn : 0 < n then
    match r with
    | .direct side R =>
      if side then fastGeneralRefCheck prior (addEdge P i j) k (b-1) R
      else fastGeneralRefCheck prior (addEdge P j i) k (b-1) R
    | .retained C c side R =>
      let K := C.unpack hn
      fastProjectionCheck P K k b c &&
      match K.keep i, K.keep j with
      | some u, some v =>
        let Q := K.induced P
        let Q' := if side then addEdge Q u v else addEdge Q v u
        fastGeneralRefCheck prior Q' (k-(maskSet n K.d).card) (b-c-1) R
      | _, _ => false
    | .extra C c R =>
      let K := C.unpack hn
      let p := if K.fixedB i j then (i,j) else (j,i)
      fastProjectionCheck P K k b c &&
      decide (K.keep i = none ∨ K.keep j = none) &&
      decide (p.1 ∈ maskSet n K.d ∨ p.2 ∈ maskSet n K.u) &&
      decide (¬(p.1 ∈ K.X P ∧ p.2 ∉ maskSet n K.u)) &&
      decide (¬(p.2 ∈ K.Y P ∧ p.1 ∉ maskSet n K.d)) &&
      fastGeneralRefCheck prior (K.induced P) (k-(maskSet n K.d).card) (b-c-1) R
  else false

theorem firstRuleCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {i j : Fin n} {r : FirstRule}
    (hp : ∀ q ∈ prior, q.Sound) (hne : i ≠ j)
    (h : firstRuleCheck prior P k b i j r = true) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel P) k b := by
  by_cases hn : 0 < n
  · cases r <;> simp only [firstRuleCheck,dif_pos hn] at h
    case direct side R =>
      intro a t ht
      have hc := selectsWithin_children (rel P) i j a t k b ht
      cases side
      · exact (noSelection_weaken (branch_le_addEdge P j i) (fastGeneralRefCheck_sound hp h)) ⟨t,hc.2⟩
      · exact (noSelection_weaken (branch_le_addEdge P i j) (fastGeneralRefCheck_sound hp h)) ⟨a,hc.1⟩
    case retained C c side R =>
      let K := C.unpack hn
      simp only [Bool.and_eq_true] at h
      obtain ⟨hh,hr⟩ := h
      cases hi : K.keep i with
      | none => simp [K,hi] at hr
      | some u =>
        cases hj : K.keep j with
        | none => simp [K,hi,hj] at hr
        | some v =>
          have hf := fastProjectionCheck_valid hh
          apply retainedCheck_sound hf hi hj
          cases side
          · right
            apply fastGeneralRefCheck_sound hp
            simpa [K,hi,hj] using hr
          · left
            apply fastGeneralRefCheck_sound hp
            simpa [K,hi,hj] using hr
    case extra C c R =>
      let K := C.unpack hn
      let p := if K.fixedB i j then (i,j) else (j,i)
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hv,hDel⟩,hS⟩,hX⟩,hY⟩,hr⟩ := h
      apply extraCheck_sound (fastProjectionCheck_valid hv) hne hDel p
      · intro hV
        dsimp [p]
        rw [K.fixedB_eq hV]
      · exact hS
      · exact hX
      · exact hY
      · exact fastGeneralRefCheck_sound hp hr
  · simp [firstRuleCheck,hn] at h

#print axioms firstRuleCheck_sound
end SelectionProjection.Certificate
