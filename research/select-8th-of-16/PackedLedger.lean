import FastLeaf
import FastPhi
import ExtremeCheck
import CertificateLedger
namespace SelectionProjection.Certificate

structure PackedClaim where
  n : ℕ
  k : ℕ
  b : ℕ
  rows : Array ℕ

def decode (n : ℕ) (rows : Array ℕ) : Matrix n :=
  fun i j => (rows[i.val]!).testBit j.val

def PackedClaim.Sound (c : PackedClaim) : Prop := Hard (decode c.n c.rows) c.k c.b

def Reference (n : ℕ) := ℕ × (Fin n → Fin n)

def refCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (ref : Reference n) : Bool :=
  match prior[ref.1]? with
  | none => false
  | some c => decide (c.n = n ∧ c.k = k ∧ b ≤ c.b) &&
      renameCheck P (decode n c.rows) ref.2

theorem refCheck_sound {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (ref : Reference n)
    (hp : ∀ c, c ∈ prior → c.Sound)
    (h : refCheck prior P k b ref = true) : Hard P k b := by
  unfold refCheck at h
  split at h
  · contradiction
  · rename_i c hc
    have hcs := hp c (Array.mem_iff_getElem?.mpr ⟨ref.1,hc⟩)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hn,hk,hb⟩,hr⟩ := h
    have hq : Hard (decode n c.rows) k b := by
      have hq0 : Hard (decode c.n c.rows) c.k c.b := hcs
      cases c with
      | mk m j a rows =>
        dsimp at hn hk hb hr hq0 ⊢
        subst m
        subst j
        exact budget_weaken hb hq0
    exact renameCheck_sound hr hq

/-- Explicit witness per unordered pair, with either outcome and an earlier
reference. Known pairs are skipped. Both directions are checked by the
same rule, so there is no reliance on a canonical hash or search ordering. -/
def branchRefCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n)
    (k b : ℕ) (choice : Fin n → Fin n → Bool × Reference n) : Bool :=
  leafNoCheck P k &&
  allFin n fun i => allFin n fun j =>
    if i == j || P i j || P j i then true else
      let (side, ref) := choice i j
      if side then refCheck prior (addEdge P i j) k b ref
      else refCheck prior (addEdge P j i) k b ref

theorem branchRefCheck_sound {n : ℕ} {prior : Array PackedClaim}
    {P : Matrix n} {k b : ℕ} {choice : Fin n → Fin n → Bool × Reference n}
    (hp : ∀ c, c ∈ prior → c.Sound)
    (h : branchRefCheck prior P k b choice = true) : Hard P k (b+1) := by
  simp only [branchRefCheck,Bool.and_eq_true,allFin_iff] at h
  apply refutation_step (rel P) k b (leafNoCheck_sound h.1)
  intro i j hne hij hji
  have h0 : P i j = false := by cases hh : P i j <;> simp_all [rel]
  have h1 : P j i = false := by cases hh : P j i <;> simp_all [rel]
  have hh := h.2 i j
  simp only [beq_eq_false_iff_ne.mpr hne,h0,h1,Bool.or_self,if_false] at hh
  cases hc : choice i j with
  | mk side ref =>
    rw [hc] at hh
    cases side
    · exact Or.inr (noSelection_weaken (branch_le_addEdge P j i) (refCheck_sound prior _ _ _ ref hp hh))
    · exact Or.inl (noSelection_weaken (branch_le_addEdge P i j) (refCheck_sound prior _ _ _ ref hp hh))

/-- The array ledger extends only after a locally verified rule.
The array can contain states of different sizes and ranks. -/
def verifyLedger (step : Array PackedClaim → PackedClaim → ℕ → Bool) :
    Array PackedClaim → List (PackedClaim × ℕ) → Bool
  | _, [] => true
  | prior, (c,rule)::rest => step prior c rule && verifyLedger step (prior.push c) rest

theorem verifyLedger_sound (step : Array PackedClaim → PackedClaim → ℕ → Bool)
    (hs : ∀ prior c rule, (∀ q, q ∈ prior → q.Sound) → step prior c rule = true → c.Sound)
    (prior : Array PackedClaim) (rows : List (PackedClaim × ℕ))
    (hp : ∀ q, q ∈ prior → q.Sound) (h : verifyLedger step prior rows = true) :
    ∀ q ∈ rows, q.1.Sound := by
  induction rows generalizing prior with
  | nil => simp
  | cons c rest ih =>
    rcases c with ⟨c,rule⟩
    simp only [verifyLedger,Bool.and_eq_true] at h
    have hc := hs prior c rule hp h.1
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hh
    · exact hc
    · apply ih (prior.push c) _ h.2 q hh
      intro x hx
      rcases Array.mem_push.mp hx with hx|rfl
      · exact hp x hx
      · exact hc

#print axioms refCheck_sound
#print axioms branchRefCheck_sound
#print axioms verifyLedger_sound
end SelectionProjection.Certificate
