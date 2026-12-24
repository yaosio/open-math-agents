import PackedLedger
namespace SelectionProjection.Certificate

def fastRenameCheck {n : ℕ} (P Q : Matrix n) (f : Fin n → Fin n) : Bool :=
  allFin n (fun i => allFin n (fun j => !(f i == f j) || i == j)) &&
  allFin n (fun i => allFin n (fun j => !P i j || Q (f i) (f j)))

theorem fastRenameCheck_sound {n : ℕ} {P Q : Matrix n} {f : Fin n → Fin n}
    {k b : ℕ} (h : fastRenameCheck P Q f = true) (hq : Hard Q k b) : Hard P k b := by
  simp only [fastRenameCheck,Bool.and_eq_true,allFin_iff] at h
  have hi : Function.Injective f := by
    intro i j hij
    have hh := h.1 i j
    simpa [hij] using hh
  have hs : Function.Surjective f := Finite.surjective_of_injective hi
  have hp : ∀ i j, rel P i j → rel Q (f i) (f j) := by
    intro i j hP
    have hh := h.2 i j
    simpa [rel,hP,show P i j = true from hP] using hh
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hi,hs⟩
  rintro ⟨t,ht⟩
  exact hq ⟨t.rename e,selectsWithin_rename t e (rel P) (rel Q) k b hp ht⟩

def fastRefCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (ref : Reference n) : Bool :=
  match prior[ref.1]? with
  | none => false
  | some c => decide (c.n = n ∧ c.k = k ∧ b ≤ c.b) &&
      fastRenameCheck P (decode n c.rows) ref.2

theorem fastRefCheck_sound {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (ref : Reference n) (hp : ∀ c, c ∈ prior → c.Sound)
    (h : fastRefCheck prior P k b ref = true) : Hard P k b := by
  unfold fastRefCheck at h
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
    exact fastRenameCheck_sound hr hq

#print axioms fastRefCheck_sound
end SelectionProjection.Certificate
