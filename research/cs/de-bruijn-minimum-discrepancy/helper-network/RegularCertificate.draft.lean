import Mathlib

/-! Uncompiled generic proof-interface draft for certifying all-length
regular-language paths by finite potential/invariant checks. The
mathematical argument is in weighted_dfa_safety.md. -/
namespace SadieRegularCertificate

inductive WordPath {σ α : Type} (step : σ → α → σ → Prop) :
    σ → List α → σ → Prop
  | nil (s : σ) : WordPath step s [] s
  | cons {s t u : σ} {a : α} {w : List α}
      (h : step s a t) (tail : WordPath step t w u) :
      WordPath step s (a :: w) u

theorem forwardPotential {σ α : Type} {step : σ → α → σ → Prop}
    (pot : σ → Nat) (weight : α → Nat)
    (hlocal : ∀ s a t, step s a t → pot t ≤ pot s + weight a)
    {s t : σ} {w : List α} (h : WordPath step s w t) :
    pot t ≤ pot s + (w.map weight).sum := by
  induction h with
  | nil x => simp
  | cons hstep htail ih =>
      simp only [List.map_cons, List.sum_cons]
      have hh := hlocal _ _ _ hstep
      omega

theorem backwardPotential {σ α : Type} {step : σ → α → σ → Prop}
    (pot : σ → Nat) (weight : α → Nat)
    (hlocal : ∀ s a t, step s a t → pot s ≤ weight a + pot t)
    {s t : σ} {w : List α} (h : WordPath step s w t) :
    pot s ≤ (w.map weight).sum + pot t := by
  induction h with
  | nil x => simp
  | cons hstep htail ih =>
      simp only [List.map_cons, List.sum_cons]
      have hh := hlocal _ _ _ hstep
      omega

theorem reachableInvariant {σ α : Type} {step : σ → α → σ → Prop}
    (good : σ → Prop)
    (hlocal : ∀ s a t, good s → step s a t → good t)
    {s t : σ} {w : List α} (h : WordPath step s w t) :
    good s → good t := by
  induction h with
  | nil x => exact id
  | cons hstep htail ih =>
      intro hs
      exact ih (hlocal _ _ _ hs hstep)

theorem splitLowerBound {σ α : Type}
    {step : σ → α → σ → Prop}
    (p s : σ → Nat) (wp ws : α → Nat)
    (hp : ∀ x a y, step x a y → p y ≤ p x + wp a)
    (hs : ∀ x a y, step x a y → s x ≤ ws a + s y)
    {start cut finish : σ} {P S : List α} {bound : Nat}
    (hstart : p start = 0) (hfinish : s finish = 0)
    (hP : WordPath step start P cut)
    (hS : WordPath step cut S finish)
    (hcut : bound ≤ p cut + s cut) :
    bound ≤ (P.map wp).sum + (S.map ws).sum := by
  have h1 := forwardPotential p wp hp hP
  have h2 := backwardPotential s ws hs hS
  omega

end SadieRegularCertificate
