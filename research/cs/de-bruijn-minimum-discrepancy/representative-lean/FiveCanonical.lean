import FiveOrbitKey
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic
namespace FiveCanonical
open Equiv Equiv.Perm FiveRegister FiveDelta FiveOrbitKey

def code {n:Nat} (s:State n) : Nat :=
  Nat.ofDigits 5 (List.ofFn (fun i => (s i).val)).reverse

theorem code_inj {n:Nat} : Function.Injective (@code n) := by
  intro s t h
  have hs : ((List.ofFn (fun i => (s i).val)).reverse).length = n+1 ∧
      ∀ x∈(List.ofFn (fun i => (s i).val)).reverse,x<5 := by
    constructor
    · simp
    · intro x hx
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
      rw [←hi];exact (s i).isLt
  have ht : ((List.ofFn (fun i => (t i).val)).reverse).length = n+1 ∧
      ∀ x∈(List.ofFn (fun i => (t i).val)).reverse,x<5 := by
    constructor
    · simp
    · intro x hx
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
      rw [←hi];exact (t i).isLt
  have H := Nat.injOn_ofDigits (by decide : 1<5) (n+1) hs ht h
  have E := List.reverse_inj.mp H
  have E' := List.ofFn_inj.mp E
  funext i
  exact Fin.ext (congrFun E' i)

def codes {n:Nat} (s:State n) : Finset Nat :=
  (Finset.range (n+1)).image (fun r => code ((R n^r) (delta s)))

theorem codes_nonempty {n:Nat} (s:State n) : (codes s).Nonempty :=
  ⟨code (delta s),Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp⟩⟩

def key {n:Nat} (s:State n) : Nat := (codes s).min' (codes_nonempty s)

theorem key_sound {n:Nat} (hn:0<n) {s t:State n} (h:key s=key t) :
    (F n).SameCycle s t := by
  have hs := Finset.min'_mem (codes s) (codes_nonempty s)
  have ht := Finset.min'_mem (codes t) (codes_nonempty t)
  change key s∈codes s at hs
  change key t∈codes t at ht
  obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp hs
  obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp ht
  have E := code_inj (ei.trans (h.trans ej.symm))
  have E' : delta ((F n^i) s)=delta ((F n^j) t) := by
    rw [delta_rotate hn,delta_rotate hn,E]
  have H : (F n).SameCycle ((F n^i) s) ((F n^j) t) :=
    same_of_delta hn (k:=0) (by simpa using E'.symm)
  have A:(F n).SameCycle s ((F n^i) s):=SameCycle.rfl.pow_right
  have B:(F n).SameCycle t ((F n^j) t):=SameCycle.rfl.pow_right
  exact A.trans (H.trans B.symm)

theorem codes_subset {n:Nat} (hn:0<n) {s t:State n}
    (h:(F n).SameCycle s t) : codes t ⊆ codes s := by
  obtain ⟨r,hr,H⟩ := (bounded_delta_iff hn s t).mp h
  intro x hx
  obtain ⟨i,hi,E⟩ := Finset.mem_image.mp hx
  rw [←E,H,←mul_apply,←pow_add,rotate_mod]
  exact Finset.mem_image.mpr ⟨(i+r)%(n+1),Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),rfl⟩

theorem key_complete {n:Nat} (hn:0<n) {s t:State n} (h:(F n).SameCycle s t) :
    key s=key t := by
  have H:codes s=codes t:=Finset.Subset.antisymm (codes_subset hn h.symm) (codes_subset hn h)
  unfold key
  congr

theorem key_iff {n:Nat} (hn:0<n) {s t:State n} :
    key s=key t ↔ (F n).SameCycle s t :=
  ⟨key_sound hn,key_complete hn⟩
end FiveCanonical
#print axioms FiveCanonical.key_iff
