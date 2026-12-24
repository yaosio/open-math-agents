import CertificateBranch
namespace SelectionProjection.Certificate

structure Claim (n : ℕ) where
  P : Matrix n
  k : ℕ
  b : ℕ

def Claim.Sound {n : ℕ} (c : Claim n) : Prop := Hard c.P c.k c.b

def sameClaim {n : ℕ} (a b : Claim n) : Bool :=
  decide (a.k = b.k ∧ a.b = b.b ∧ ∀ i j, a.P i j = b.P i j)

theorem sameClaim_sound {n : ℕ} {a b : Claim n}
    (h : sameClaim a b = true) (hb : b.Sound) : a.Sound := by
  have hh := of_decide_eq_true h
  have hP : a.P = b.P := funext fun i => funext fun j => hh.2.2 i j
  unfold Claim.Sound at *
  rw [hP, hh.1, hh.2.1]
  exact hb

/-- A checked finite bijection may identify an earlier hard state with a
later state. A relation inclusion is enough, not exact equality. -/
def renameCheck {n : ℕ} (P Q : Matrix n) (f : Fin n → Fin n) : Bool :=
  decide (Function.Bijective f ∧ ∀ i j, P i j = true → Q (f i) (f j) = true)

theorem renameCheck_sound {n : ℕ} {P Q : Matrix n} {f : Fin n → Fin n}
    {k b : ℕ} (h : renameCheck P Q f = true) (hq : Hard Q k b) :
    Hard P k b := by
  have hf := of_decide_eq_true h
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f hf.1
  rintro ⟨t,ht⟩
  exact hq ⟨t.rename e, selectsWithin_rename t e (rel P) (rel Q) k b hf.2 ht⟩

theorem budget_weaken {n : ℕ} {P : Matrix n} {k a b : ℕ}
    (hab : a ≤ b) (h : Hard P k b) : Hard P k a := by
  rintro ⟨t,ht⟩
  apply h
  refine ⟨t,?_⟩
  intro v hv hp
  obtain ⟨hr,hc⟩ := ht v hv hp
  exact ⟨hr,hc.trans hab⟩

/-- Chronological ledger: each row is checked exclusively against earlier
rows. The proof works for any certificate rule family satisfying the local
soundness condition. No circular references can be accepted. -/
def ledgerCheck {n : ℕ} (step : List (Claim n) → Claim n → Bool) :
    List (Claim n) → List (Claim n) → Bool
  | _, [] => true
  | prior, c::cs => step prior c && ledgerCheck step (c::prior) cs

theorem ledgerCheck_sound {n : ℕ}
    (step : List (Claim n) → Claim n → Bool)
    (hs : ∀ prior c, (∀ q ∈ prior, q.Sound) → step prior c = true → c.Sound)
    (prior rows : List (Claim n)) (hp : ∀ q ∈ prior, q.Sound)
    (h : ledgerCheck step prior rows = true) :
    ∀ q ∈ rows, q.Sound := by
  induction rows generalizing prior with
  | nil => simp
  | cons c cs ih =>
    simp only [ledgerCheck, Bool.and_eq_true] at h
    have hc := hs prior c hp h.1
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hc
    · apply ih (c::prior) _ h.2 q hq
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hc
      · exact hp r hr

#print axioms ledgerCheck_sound
#print axioms renameCheck_sound
end SelectionProjection.Certificate
