import Lean

/-! Prolonging a Latin square along a transversal preserves the Latin property.
The proof is type-generic, with no cardinality assumption. -/
namespace LatinProlong

def Bij {A B : Type} (f : A → B) : Prop :=
  Function.Injective f ∧ Function.Surjective f

def lift {A B : Type} (f : A → B) : Option A → Option B
  | none => none
  | some a => some (f a)

def bump {A B : Type} [DecidableEq A] (f : A → B) (x : A) :
    Option A → Option B
  | none => some (f x)
  | some y => if y = x then none else some (f y)

theorem lift_bij {A B : Type} (f : A → B) (hf : Bij f) : Bij (lift f) := by
  refine ⟨?_,?_⟩
  · intro a b h
    cases a <;> cases b <;> simp [lift] at h ⊢
    exact hf.1 h
  · intro b
    cases b with
    | none => exact ⟨none,rfl⟩
    | some b =>
      obtain ⟨a,ha⟩ := hf.2 b
      exact ⟨some a, by simp [lift,ha]⟩

theorem bump_bij {A B : Type} [DecidableEq A] (f : A → B) (x : A)
    (hf : Bij f) : Bij (bump f x) := by
  refine ⟨?_,?_⟩
  · intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        by_cases hb : b = x
        · simp [bump,hb] at h
        · simp [bump,hb] at h
          exact False.elim (hb (hf.1 h).symm)
    | some a =>
      cases b with
      | none =>
        by_cases ha : a = x
        · simp [bump,ha] at h
        · simp [bump,ha] at h
          exact False.elim (ha (hf.1 h))
      | some b =>
        by_cases ha : a = x <;> by_cases hb : b = x
        · simp [ha,hb]
        · simp [bump,ha,hb] at h
        · simp [bump,ha,hb] at h
        · simp [bump,ha,hb] at h
          exact congrArg some (hf.1 h)
  · intro b
    cases b with
    | none => exact ⟨some x, by simp [bump]⟩
    | some b =>
      obtain ⟨y,hy⟩ := hf.2 b
      by_cases h : y = x
      · exact ⟨none, by simp [bump,← h,hy]⟩
      · exact ⟨some y, by simp [bump,h,hy]⟩

theorem comp_bij {A B C : Type} (f : A → B) (g : B → C)
    (hf : Bij f) (hg : Bij g) : Bij (fun a => g (f a)) := by
  refine ⟨fun a b h => hf.1 (hg.1 h),?_⟩
  intro c
  obtain ⟨b,hb⟩ := hg.2 c
  obtain ⟨a,ha⟩ := hf.2 b
  exact ⟨a,by simp [ha,hb]⟩

def Latin {A B C : Type} (L : A → B → C) : Prop :=
  (∀ a, Bij (L a)) ∧ (∀ b, Bij (fun a => L a b))

def prolong {A B C : Type} [DecidableEq B] (L : A → B → C)
    (t : A → B) (inv : B → A) : Option A → Option B → Option C
  | none, none => none
  | none, some b => some (L (inv b) b)
  | some a, none => some (L a (t a))
  | some a, some b => if b=t a then none else some (L a b)

theorem prolong_latin {A B C : Type} [DecidableEq A] [DecidableEq B]
    (L : A → B → C) (t : A → B) (inv : B → A)
    (hL : Latin L)
    (hl : ∀ a, inv (t a) = a)
    (hr : ∀ b, t (inv b) = b)
    (ht : Bij (fun a => L a (t a))) :
    Latin (prolong L t inv) := by
  have hinv : Bij inv := by
    refine ⟨?_,?_⟩
    · intro a b h
      rw [← hr a, ← hr b, h]
    · intro a
      exact ⟨t a,hl a⟩
  refine ⟨?_,?_⟩
  · intro a
    cases a with
    | none =>
      have he : prolong L t inv none = lift (fun b => L (inv b) (t (inv b))) := by
        funext b
        cases b <;> simp [prolong,lift,hr]
      rw [he]
      exact lift_bij _ (comp_bij inv (fun a => L a (t a)) hinv ht)
    | some a =>
      have he : prolong L t inv (some a) = bump (L a) (t a) := by
        funext b; cases b <;> rfl
      rw [he]
      exact bump_bij _ _ (hL.1 a)
  · intro b
    cases b with
    | none =>
      have he : (fun a => prolong L t inv a none) = lift (fun a => L a (t a)) := by
        funext a; cases a <;> rfl
      rw [he]
      exact lift_bij _ ht
    | some b =>
      have he : (fun a => prolong L t inv a (some b)) = bump (fun a => L a b) (inv b) := by
        funext a
        cases a with
        | none => rfl
        | some a =>
          have heq : b = t a ↔ a = inv b := by
            constructor
            · intro h; rw [h,hl]
            · intro h; rw [h,hr]
          simp [prolong,bump,heq]
      rw [he]
      exact bump_bij _ _ (hL.2 b)

end LatinProlong

#print axioms LatinProlong.prolong_latin
