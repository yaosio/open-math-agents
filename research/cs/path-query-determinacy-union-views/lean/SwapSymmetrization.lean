import Mathlib.Logic.Equiv.Fin.Basic

namespace OMA.S_path_query_determinacy_union_views

-- The definitions from the original statement, verbatim.
def Walk {m : ℕ} (E : Fin m → Fin m → Prop) : ℕ → Fin m → Fin m → Prop
  | 0, u, v => u = v
  | ℓ + 1, u, v => ∃ w, E u w ∧ Walk E ℓ w v

def query {m : ℕ} (E : Fin m → Fin m → Prop) (S : List ℕ) (u v : Fin m) : Prop :=
  ∃ ℓ ∈ S, Walk E ℓ u v

def Determines (Ss : List (List ℕ)) (k : ℕ) : Prop :=
  ∀ (m : ℕ) (E F : Fin m → Fin m → Prop),
    (∀ S ∈ Ss, ∀ u v, query E S u v ↔ query F S u v) →
      ∀ u v, Walk E k u v ↔ Walk F k u v

def SwapDetermines (Ss : List (List ℕ)) (k : ℕ) : Prop :=
  ∀ (m : ℕ) (E : Fin m → Fin m → Prop) (σ : Fin m ≃ Fin m),
    Function.Involutive σ → (∀ x, σ x ≠ x) →
    (∀ S ∈ Ss, ∀ u v, query E S u v ↔ query E S (σ u) (σ v)) →
      ∀ u v, Walk E k u v ↔ Walk E k (σ u) (σ v)

-- The type-generic auxiliary definitions allow disjoint union directly.
def TWalk {α : Type*} (E : α → α → Prop) : ℕ → α → α → Prop
  | 0, u, v => u = v
  | ℓ + 1, u, v => ∃ w, E u w ∧ TWalk E ℓ w v

def TQuery {α : Type*} (E : α → α → Prop) (S : List ℕ) (u v : α) : Prop :=
  ∃ ℓ ∈ S, TWalk E ℓ u v

lemma walk_twalk {m : ℕ} (E : Fin m → Fin m → Prop) (ℓ : ℕ) (u v : Fin m) :
    Walk E ℓ u v ↔ TWalk E ℓ u v := by
  induction ℓ generalizing u v with
  | zero => rfl
  | succ n ih => simp only [Walk, TWalk, ih]

lemma walk_transport {α β : Type*} (e : α ≃ β) (E : β → β → Prop)
    (ℓ : ℕ) (u v : α) :
    TWalk (fun a b => E (e a) (e b)) ℓ u v ↔ TWalk E ℓ (e u) (e v) := by
  induction ℓ generalizing u v with
  | zero => simp [TWalk]
  | succ n ih =>
    simp only [TWalk, ih]
    constructor
    · rintro ⟨w, he, hp⟩
      exact ⟨e w, he, hp⟩
    · rintro ⟨w, he, hp⟩
      exact ⟨e.symm w, by simpa using he, by simpa using hp⟩

def sumGraph {α : Type*} (E F : α → α → Prop) : α ⊕ α → α ⊕ α → Prop
  | .inl x, .inl y => E x y
  | .inr x, .inr y => F x y
  | _, _ => False

lemma sumGraph_walk {α : Type*} (E F : α → α → Prop) (ℓ : ℕ) :
    ∀ x y, TWalk (sumGraph E F) ℓ x y ↔
      match x, y with
      | .inl a, .inl b => TWalk E ℓ a b
      | .inr a, .inr b => TWalk F ℓ a b
      | _, _ => False := by
  induction ℓ with
  | zero =>
    rintro (a | a) (b | b) <;> simp [TWalk]
  | succ n ih =>
    rintro (a | a) (b | b) <;> simp only [TWalk]
    · constructor
      · rintro ⟨w | w, hw, hp⟩
        · exact ⟨w, hw, (ih _ _).mp hp⟩
        · exact False.elim hw
      · rintro ⟨w, hw, hp⟩
        exact ⟨Sum.inl w, hw, (ih _ _).mpr hp⟩
    · rw [iff_false]
      rintro ⟨w | w, hw, hp⟩
      · exact (ih _ _).mp hp
      · exact False.elim hw
    · rw [iff_false]
      rintro ⟨w | w, hw, hp⟩
      · exact False.elim hw
      · exact (ih _ _).mp hp
    · constructor
      · rintro ⟨w | w, hw, hp⟩
        · exact False.elim hw
        · exact ⟨w, hw, (ih _ _).mp hp⟩
      · rintro ⟨w, hw, hp⟩
        exact ⟨Sum.inr w, hw, (ih _ _).mpr hp⟩

def sumSwap (α : Type*) : α ⊕ α ≃ α ⊕ α where
  toFun | .inl a => .inr a | .inr a => .inl a
  invFun | .inl a => .inr a | .inr a => .inl a
  left_inv := by rintro (a | a) <;> rfl
  right_inv := by rintro (a | a) <;> rfl

lemma determines_iff_swapDetermines (Ss : List (List ℕ)) (k : ℕ) :
    Determines Ss k ↔ SwapDetermines Ss k := by
  constructor
  · intro h m E σ _ _ hv u v
    let F : Fin m → Fin m → Prop := fun a b => E (σ a) (σ b)
    have hw (n : ℕ) (a b : Fin m) : Walk F n a b ↔ Walk E n (σ a) (σ b) :=
      (walk_twalk F n a b).trans ((walk_transport σ E n a b).trans (walk_twalk E n _ _).symm)
    have hq (S : List ℕ) (a b : Fin m) : query F S a b ↔ query E S (σ a) (σ b) := by
      simp only [query, hw]
    exact (h m E F (fun S hS a b => (hv S hS a b).trans (hq S a b).symm) u v).trans (hw k u v)
  · intro h m E F hv u v
    let G := sumGraph E F
    let τ := sumSwap (Fin m)
    let e : (Fin m ⊕ Fin m) ≃ Fin (m+m) := finSumFinEquiv
    let H : Fin (m+m) → Fin (m+m) → Prop := fun a b => G (e.symm a) (e.symm b)
    let σ : Fin (m+m) ≃ Fin (m+m) := e.symm.trans (τ.trans e)
    have hσ (x : Fin m ⊕ Fin m) : σ (e x) = e (τ x) := by simp [σ]
    have hInv : Function.Involutive σ := by
      intro a
      obtain ⟨x, rfl⟩ := e.surjective a
      rw [hσ, hσ]
      cases x <;> rfl
    have hFree (a : Fin (m+m)) : σ a ≠ a := by
      obtain ⟨x, rfl⟩ := e.surjective a
      rw [hσ]
      intro hh
      have := e.injective hh
      cases x <;> contradiction
    have hLift (n : ℕ) (x y : Fin m ⊕ Fin m) : Walk H n (e x) (e y) ↔ TWalk G n x y := by
      rw [walk_twalk, show H = (fun a b => G (e.symm a) (e.symm b)) from rfl, walk_transport]
      simp
    have hLiftQ (S : List ℕ) (x y : Fin m ⊕ Fin m) : query H S (e x) (e y) ↔ TQuery G S x y := by
      simp only [query, TQuery, hLift]
    have hView (S : List ℕ) (hS : S ∈ Ss) (x y : Fin m ⊕ Fin m) :
        TQuery G S x y ↔ TQuery G S (τ x) (τ y) := by
      have hx : ∀ a b, (∃ n ∈ S, TWalk E n a b) ↔ (∃ n ∈ S, TWalk F n a b) := by
        intro a b
        simpa only [query, walk_twalk] using hv S hS a b
      cases x <;> cases y <;>
        simp only [TQuery, G, τ, sumSwap, Equiv.coe_fn_mk, sumGraph_walk] <;>
        first | exact hx _ _ | exact (hx _ _).symm
    have hView' (S : List ℕ) (hS : S ∈ Ss) (a b : Fin (m+m)) :
        query H S a b ↔ query H S (σ a) (σ b) := by
      obtain ⟨x, rfl⟩ := e.surjective a
      obtain ⟨y, rfl⟩ := e.surjective b
      rw [hσ, hσ, hLiftQ, hLiftQ]
      exact hView S hS x y
    have ht := h (m+m) H σ hInv hFree hView' (e (Sum.inl u)) (e (Sum.inl v))
    rw [hσ, hσ, hLift, hLift] at ht
    simpa only [G, τ, sumSwap, Equiv.coe_fn_mk, sumGraph_walk, ← walk_twalk] using ht

end OMA.S_path_query_determinacy_union_views

#print axioms OMA.S_path_query_determinacy_union_views.determines_iff_swapDetermines
