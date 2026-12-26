import Augment
import BuildAlternating
namespace RainbowCut
open CycleSplice CycleCut Augment BuildAlternating PathDouble LatinProlong

variable {A:Type} (P:System A) (O:CyclicOrder (Option A))
variable (hne:∀ x, O.next x≠x)
variable (rain:∀ i, Unique (fun u=>u≠O.prev none ∧ (u,O.next u)∈edges P i))

include hne in
theorem distinct_cut (a:A) : O.prev (some a) ≠ some a := by
  intro h
  have H:=O.right (some a)
  rw [h] at H
  exact hne _ H

noncomputable def color (a:A) : A :=
  Classical.choose (edge_cover P (O.prev (some a)) (some a) (distinct_cut O hne a))

theorem color_spec (a:A) : (O.prev (some a),some a)∈edges P (color P O hne a) :=
  (Classical.choose_spec (edge_cover P (O.prev (some a)) (some a) (distinct_cut O hne a))).1

theorem color_unique (a i:A) (h:(O.prev (some a),some a)∈edges P i) :
    i=color P O hne a :=
  (Classical.choose_spec (edge_cover P (O.prev (some a)) (some a) (distinct_cut O hne a))).2 i h

theorem prev_some_ne (a:A) : O.prev (some a) ≠ O.prev none := by
  intro h
  have H := congrArg O.next h
  rw [O.right,O.right] at H
  cases H

include rain in
theorem color_inj : Function.Injective (color P O hne) := by
  intro a b h
  obtain ⟨u,hu,H⟩ := rain (color P O hne a)
  have h1 := H (O.prev (some a)) ⟨prev_some_ne O a,by rw [O.right]; exact color_spec P O hne a⟩
  have h2 := H (O.prev (some b)) ⟨prev_some_ne O b,by rw [O.right,h]; exact color_spec P O hne b⟩
  have Eq := congrArg O.next (h1.trans h2.symm)
  rw [O.right,O.right] at Eq
  exact Option.some.inj Eq

include rain in
theorem color_surj : Function.Surjective (color P O hne) := by
  intro i
  obtain ⟨u,⟨hu,he⟩,H⟩ := rain i
  cases Hn : O.next u with
  | none =>
    have H1 := O.left u
    rw [Hn] at H1
    exact False.elim (hu H1.symm)
  | some a =>
    have H1 := O.left u
    rw [Hn] at H1
    rw [Hn,←H1] at he
    exact ⟨a,(color_unique P O hne a i he).symm⟩

noncomputable def cutFor (a:A) :
    Cut (Option A) (aug P (color P O hne a)) (O.prev (some a)) (some a) :=
  Classical.choice (cut_at _ (aug_nonempty _ _) (aug_nodup _ _) _ _
    (color_spec P O hne a))

noncomputable def newRow : Option A → List (Option A)
  | none => O.row none
  | some a => (cutFor P O hne a).row

theorem new_start (a:Option A) : (newRow P O hne a).head?=some a := by
  cases a with
  | none => exact O.head none
  | some a => exact (cutFor P O hne a).start

theorem new_end (a:Option A) : (newRow P O hne a).getLast?=some (O.prev a) := by
  cases a with
  | none => exact O.last none
  | some a => exact (cutFor P O hne a).finish

theorem new_nodup (a:Option A) : (newRow P O hne a).Nodup := by
  cases a with
  | none => exact O.nodup none
  | some a => exact (cutFor P O hne a).perm.nodup_iff.mpr (aug_nodup _ _)

theorem new_full (a b:Option A) : b∈newRow P O hne a := by
  cases a with
  | none => exact O.full none b
  | some a => exact (cutFor P O hne a).perm.mem_iff.mpr (aug_full _ _ _)

theorem cut_arcs (s:A) (a b:Option A) :
    (a,b)∈chain (newRow P O hne (some s)) ↔
      (a,b)∈edges P (color P O hne s) ∧ (a,b)≠(O.prev (some s),some s) :=
  (cutFor P O hne s).arcs a b (aug_nonempty _ _)

theorem prev_bij : Bij O.prev := by
  refine ⟨?_,?_⟩
  · intro a b h
    rw [←O.right a,←O.right b,h]
  · intro a
    exact ⟨O.next a,O.left a⟩

include rain in
theorem new_cover (a b:Option A) (h:a≠b) :
    Unique (fun i=>(a,b)∈chain (newRow P O hne i)) := by
  by_cases hb : (a,b)∈chain (O.row none)
  · refine ⟨none,hb,?_⟩
    intro z hz
    cases z with
    | none => rfl
    | some s =>
      obtain ⟨ha,hb⟩ := (O.arcs none a b).1 hb
      obtain ⟨he,hne'⟩ := (cut_arcs P O hne s a b).1 hz
      obtain ⟨u,hu,H⟩ := rain (color P O hne s)
      have h1 := H a ⟨ha,by rw [←hb]; exact he⟩
      have h2 := H (O.prev (some s)) ⟨prev_some_ne O s,by rw [O.right]; exact color_spec P O hne s⟩
      have ha' := h1.trans h2.symm
      rw [ha',O.right] at hb
      exact False.elim (hne' (Prod.ext ha' hb))
  · obtain ⟨i,hi,hu⟩ := edge_cover P a b h
    obtain ⟨s,hs⟩ := color_surj P O hne rain i
    have hcut : (a,b)≠(O.prev (some s),some s) := by
      intro he
      have H1:=congrArg Prod.fst he
      have H2:=congrArg Prod.snd he
      change a=O.prev (some s) at H1
      change b=some s at H2
      apply hb
      apply (O.arcs none a b).2
      rw [H1,H2,O.right]
      exact ⟨prev_some_ne O s,rfl⟩
    refine ⟨some s,(cut_arcs P O hne s a b).2 ⟨by rw [hs]; exact hi,hcut⟩,?_⟩
    intro z hz
    cases z with
    | none => exact False.elim (hb hz)
    | some z =>
      have h := hu (color P O hne z) ((cut_arcs P O hne z a b).1 hz).1
      exact congrArg some (color_inj P O hne rain (h.trans hs.symm))

noncomputable def build : System (Option A) where
  row:=newRow P O hne
  finish:=O.prev
  start_eq:=new_start P O hne
  finish_eq:=new_end P O hne
  nodup:=new_nodup P O hne
  full:=new_full P O hne
  finish_bij:=prev_bij O
  cover:=new_cover P O hne rain

end RainbowCut

#print axioms RainbowCut.build
