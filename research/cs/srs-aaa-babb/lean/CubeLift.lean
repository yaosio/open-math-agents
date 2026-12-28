import Mathlib.Tactic
import Mathlib.Data.List.Count

/- A global reduction: an inductive separator only needs to work on words
whose every letter count is divisible by three. Cubing a word lifts that
conditional separator to the full ordered cyclic cut problem. -/
namespace SrsCubeLift

abbrev Block := ℕ × ℕ × ℕ
def trip {α : Type} (u : List α) : List α := u ++ u ++ u
def neutral (u : List ℕ) : Prop := ∀ c, u.count c % 3 = 0
def src (q : List Block) : List ℕ :=
  q.flatMap (fun b => List.replicate b.1 2 ++ [b.2.2])
def dst (q : List Block) : List ℕ :=
  q.flatMap (fun b => List.replicate b.2.1 0 ++ [b.2.2 + 1])
def valid (q : List Block) : Prop :=
  ∀ b ∈ q, b.2.2 < 2 ∧ (b.1 + b.2.1) % 3 = b.2.2
def seed (a : List ℕ) : List ℕ :=
  a.flatMap (fun r => List.replicate r 0 ++ [1])

def FullInv : Prop :=
  ∃ P : List ℕ → Prop,
    (∀ a, a ≠ [] → (∀ r ∈ a, r % 3 = 0) → P (seed a)) ∧
    (∀ u v, P (u ++ v) → P (v ++ u)) ∧
    (∀ q, valid q → P (src q) → P (dst q)) ∧
    ∀ n : ℕ, 0 < n → ¬ P (List.replicate n 2)

def NeutralInv : Prop :=
  ∃ P : List ℕ → Prop,
    (∀ a, a ≠ [] → (∀ r ∈ a, r % 3 = 0) → neutral (seed a) → P (seed a)) ∧
    (∀ u v, neutral (u ++ v) → P (u ++ v) → P (v ++ u)) ∧
    (∀ q, valid q → neutral (src q) → P (src q) → P (dst q)) ∧
    ∀ n : ℕ, 0 < n → neutral (List.replicate n 2) → ¬ P (List.replicate n 2)

theorem neutral_trip (u : List ℕ) : neutral (trip u) := by
  intro c
  simp only [trip, List.count_append]
  omega

theorem trip_flatMap {α β : Type} (f : α → List β) (q : List α) :
    (trip q).flatMap f = trip (q.flatMap f) := by
  simp [trip, List.flatMap_append]

theorem trip_replicate (n c : ℕ) : trip (List.replicate n c) =
    List.replicate (n+n+n) c := by
  simp only [trip, List.replicate_append_replicate]

theorem rotate_trip (u v : List ℕ) :
    ∃ a b : List ℕ, trip (u ++ v) = a ++ b ∧ trip (v ++ u) = b ++ a := by
  refine ⟨u, v ++ u ++ v ++ u ++ v, ?_, ?_⟩ <;>
    simp [trip, List.append_assoc]

theorem full_iff_neutral : FullInv ↔ NeutralInv := by
  constructor
  · rintro ⟨P, hs, hr, ht, hf⟩
    exact ⟨P, fun a ha hv _ => hs a ha hv, fun u v _ => hr u v,
      fun q hq _ => ht q hq, fun n hn _ => hf n hn⟩
  · rintro ⟨P, hs, hr, ht, hf⟩
    refine ⟨fun w => P (trip w), ?_, ?_, ?_, ?_⟩
    · intro a ha hv
      have hne : trip a ≠ [] := by simpa [trip] using ha
      have hvalid : ∀ r ∈ trip a, r % 3 = 0 := by
        intro r h
        simp only [trip, List.mem_append] at h
        rcases h with (h|h)|h <;> exact hv r h
      have eq : seed (trip a) = trip (seed a) := by
        simp [seed, trip, List.flatMap_append]
      rw [← eq]
      exact hs _ hne hvalid (eq ▸ neutral_trip (seed a))
    · intro u v h
      obtain ⟨a,b,ha,hb⟩ := rotate_trip u v
      rw [hb]
      exact hr a b (ha ▸ neutral_trip (u ++ v)) (ha ▸ h)
    · intro q hv h
      have hvalid : valid (trip q) := by
        intro b hb
        simp only [trip, List.mem_append] at hb
        rcases hb with (hb|hb)|hb <;> exact hv b hb
      have es : src (trip q) = trip (src q) := by simp [src, trip, List.flatMap_append]
      have ed : dst (trip q) = trip (dst q) := by simp [dst, trip, List.flatMap_append]
      rw [← ed]
      exact ht _ hvalid (es ▸ neutral_trip (src q)) (es ▸ h)
    · intro n hn h
      have e := trip_replicate n 2
      exact hf (n+n+n) (by omega) (e ▸ neutral_trip (List.replicate n 2)) (e ▸ h)

/- Every cube belongs to K; no closure assumption on K itself is needed.
   Both sides of synchronized rotation and transduction are cubes.
   This permits stronger group-valued or cyclic-factor restrictions. -/
def RestrictedInv (K : List ℕ → Prop) : Prop :=
  ∃ P : List ℕ → Prop,
    (∀ a, a ≠ [] → (∀ r ∈ a, r % 3 = 0) → K (seed a) → P (seed a)) ∧
    (∀ u v, K (u ++ v) → K (v ++ u) → P (u ++ v) → P (v ++ u)) ∧
    (∀ q, valid q → K (src q) → K (dst q) → P (src q) → P (dst q)) ∧
    ∀ n : ℕ, 0 < n → K (List.replicate n 2) → ¬ P (List.replicate n 2)

theorem full_iff_restricted (K : List ℕ → Prop)
    (hK : ∀ w, K (trip w)) : FullInv ↔ RestrictedInv K := by
  constructor
  · rintro ⟨P, hs, hr, ht, hf⟩
    exact ⟨P, fun a ha hv _ => hs a ha hv, fun u v _ _ => hr u v,
      fun q hq _ _ => ht q hq, fun n hn _ => hf n hn⟩
  · rintro ⟨P, hs, hr, ht, hf⟩
    refine ⟨fun w => P (trip w), ?_, ?_, ?_, ?_⟩
    · intro a ha hv
      have hne : trip a ≠ [] := by simpa [trip] using ha
      have hvalid : ∀ r ∈ trip a, r % 3 = 0 := by
        intro r h
        simp only [trip, List.mem_append] at h
        rcases h with (h|h)|h <;> exact hv r h
      have eq : seed (trip a) = trip (seed a) := by
        simp [seed, trip, List.flatMap_append]
      rw [← eq]
      exact hs _ hne hvalid (eq ▸ hK (seed a))
    · intro u v h
      obtain ⟨a,b,ha,hb⟩ := rotate_trip u v
      rw [hb]
      exact hr a b (ha ▸ hK (u ++ v)) (hb ▸ hK (v ++ u)) (ha ▸ h)
    · intro q hv h
      have hvalid : valid (trip q) := by
        intro b hb
        simp only [trip, List.mem_append] at hb
        rcases hb with (hb|hb)|hb <;> exact hv b hb
      have es : src (trip q) = trip (src q) := by simp [src, trip, List.flatMap_append]
      have ed : dst (trip q) = trip (dst q) := by simp [dst, trip, List.flatMap_append]
      rw [← ed]
      exact ht _ hvalid (es ▸ hK (src q)) (ed ▸ hK (dst q)) (es ▸ h)
    · intro n hn h
      have e := trip_replicate n 2
      exact hf (n+n+n) (by omega) (e ▸ hK (List.replicate n 2)) (e ▸ h)

-- Exact H1/H2 assumptions of upstream srs-aaa-babb.R1.H2.R1, factored
-- through the definitional abbreviations src,dst,valid,seed above.
def UpstreamH1 : Prop :=
  ∃ P : List ℕ → Prop,
    (∀ n : ℕ, 0 < n → P (List.replicate n 1)) ∧
    (∀ u v, P (u ++ v) → P (v ++ u)) ∧
    (∀ q, valid q → P (src q) → P (dst q)) ∧
    ∀ n : ℕ, 0 < n → ¬ P (List.replicate n 2)
def UpstreamH2 : Prop :=
  ∃ P : List ℕ → Prop,
    (∀ a, (∀ r ∈ a, r % 3 = 0) → (∃ r ∈ a, 0 < r) → P (seed a)) ∧
    (∀ u v, P (u ++ v) → P (v ++ u)) ∧
    (∀ q, valid q → P (src q) → P (dst q)) ∧
    ∀ n : ℕ, 0 < n → ¬ P (List.replicate n 2)

theorem seed_zeros (n : ℕ) : seed (List.replicate n 0) = List.replicate n 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, seed] using ih

theorem neutral_yields_both (h : NeutralInv) : UpstreamH1 ∧ UpstreamH2 := by
  obtain ⟨P, hs, hr, ht, hf⟩ := full_iff_neutral.mpr h
  constructor
  · refine ⟨P, ?_, hr, ht, hf⟩
    intro n hn
    rw [← seed_zeros]
    apply hs
    · simp [hn.ne']
    · intro r h
      have : r = 0 := (List.mem_replicate.mp h).2
      simp [this]
  · refine ⟨P, ?_, hr, ht, hf⟩
    intro a ha h
    exact hs a (by rintro rfl; simp at h) ha

#print axioms full_iff_neutral
#print axioms neutral_yields_both
#print axioms full_iff_restricted
end SrsCubeLift
