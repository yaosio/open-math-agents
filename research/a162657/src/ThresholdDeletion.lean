import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace ThresholdDeletion
open Finset
open scoped BigOperators
variable {α:Type*} [DecidableEq α]
set_option linter.unusedSectionVars false

def loss (w:α→α→ℕ) (U:Finset α) (p:α):ℕ:=∑ r∈U,w r p

def stable (Q:Finset α) (w:α→α→ℕ) (s:α→ℕ) (U:Finset α):Prop:=
  ∀p∈Q,p∉U→loss w U p≤s p

def step (Q:Finset α) (w:α→α→ℕ) (s:α→ℕ) (U:Finset α):Finset α:=
  U∪Q.filter (fun p=>s p<loss w U p)

def closeN (Q:Finset α) (w:α→α→ℕ) (s:α→ℕ) : ℕ→Finset α→Finset α
  | 0,U=>U
  | k+1,U=>closeN Q w s k (step Q w s U)

theorem loss_mono {w:α→α→ℕ} {U V:Finset α} (h:U⊆V) (p:α):loss w U p≤loss w V p:=by
  unfold loss
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>Nat.zero_le _)

theorem step_extends (Q:Finset α) (w:α→α→ℕ) (s:α→ℕ) (U:Finset α):U⊆step Q w s U:=subset_union_left

theorem step_sub {Q U:Finset α} (w:α→α→ℕ) (s:α→ℕ) (h:U⊆Q):step Q w s U⊆Q:=union_subset h (filter_subset _ _)

theorem stable_iff {Q U:Finset α} {w:α→α→ℕ} {s:α→ℕ}:stable Q w s U↔step Q w s U=U:=by
  constructor
  · intro h
    apply le_antisymm _ (step_extends Q w s U)
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact hp
    · obtain ⟨hpQ,hpL⟩:=mem_filter.mp hp
      by_contra hN
      exact (not_lt_of_ge (h p hpQ hN)) hpL
  · intro h p hp hN
    by_contra hc
    have hh:p∈step Q w s U:=mem_union_right _ (mem_filter.mpr ⟨hp,by omega⟩)
    rw [h] at hh
    exact hN hh

theorem step_below {Q U V:Finset α} {w:α→α→ℕ} {s:α→ℕ} (h:U⊆V) (hV:stable Q w s V):step Q w s U⊆V:=by
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · exact h hp
  · obtain ⟨hpQ,hpL⟩:=mem_filter.mp hp
    by_contra hN
    have hb:=hV p hpQ hN
    have hl:=loss_mono (w:=w) h p
    omega

theorem close_below {Q U V:Finset α} {w:α→α→ℕ} {s:α→ℕ} (h:U⊆V) (hV:stable Q w s V) (k:ℕ):closeN Q w s k U⊆V:=by
  induction k generalizing U with
  | zero=>exact h
  | succ k ih=>exact ih (step_below h hV)

theorem close_extends {Q U:Finset α} {w:α→α→ℕ} {s:α→ℕ} (k:ℕ):U⊆closeN Q w s k U:=by
  induction k generalizing U with
  | zero=>exact Subset.rfl
  | succ k ih=>exact (step_extends Q w s U).trans ih

theorem close_sub {Q U:Finset α} {w:α→α→ℕ} {s:α→ℕ} (h:U⊆Q) (k:ℕ):closeN Q w s k U⊆Q:=by
  have hQ:stable Q w s Q:=by intro p hp hn; exact (hn hp).elim
  exact close_below h hQ k

theorem stable_same {Q U:Finset α} {w:α→α→ℕ} {s:α→ℕ} (h:stable Q w s U) (k:ℕ):closeN Q w s k U=U:=
  le_antisymm (close_below Subset.rfl h k) (close_extends k)

/-- At most |Q| rounds are needed: each nonstable round adds an element. -/
theorem stable_after {Q U:Finset α} {w:α→α→ℕ} {s:α→ℕ} (h:U⊆Q) (k:ℕ)
    (hk:Q.card≤U.card+k):stable Q w s (closeN Q w s k U):=by
  induction k generalizing U with
  | zero=>
    have hEq:U=Q:=eq_of_subset_of_card_le h (by simpa using hk)
    subst U
    simp only [closeN]; intro p hp hn; exact (hn hp).elim
  | succ k ih=>
    by_cases hS:stable Q w s U
    · rw [stable_same hS (k+1)];exact hS
    · have hlt:U.card<(step Q w s U).card:=card_lt_card (ssubset_of_subset_of_ne (step_extends Q w s U) (fun he=>hS (stable_iff.mpr he.symm)))
      exact ih (step_sub w s h) (by omega)

def closure (Q:Finset α) (w:α→α→ℕ) (s:α→ℕ) (U:Finset α):Finset α:=closeN Q w s Q.card U

theorem closure_stable {Q U:Finset α} {w:α→α→ℕ} {s:α→ℕ} (h:U⊆Q):stable Q w s (closure Q w s U):=
  stable_after h Q.card (by omega)

/-- A nonempty stable deletion avoiding T exists iff a singleton's
least forced-deletion closure avoids T. No exponential subset search. -/
theorem singleton_criterion {Q T:Finset α} {w:α→α→ℕ} {s:α→ℕ} :
    (∃U:Finset α,U.Nonempty ∧ U⊆Q ∧ Disjoint U T ∧ stable Q w s U) ↔
    (∃r∈Q,Disjoint (closure Q w s {r}) T) :=by
  constructor
  · rintro ⟨U,⟨r,hr⟩,hU,hDis,hS⟩
    exact ⟨r,hU hr,disjoint_of_subset_left (close_below (singleton_subset_iff.mpr hr) hS Q.card) hDis⟩
  · rintro ⟨r,hr,hDis⟩
    have h:{r}⊆Q:=singleton_subset_iff.mpr hr
    exact ⟨closure Q w s {r},⟨r,close_extends Q.card (mem_singleton_self r)⟩,
      close_sub h Q.card,hDis,closure_stable h⟩
#print axioms singleton_criterion
end ThresholdDeletion
