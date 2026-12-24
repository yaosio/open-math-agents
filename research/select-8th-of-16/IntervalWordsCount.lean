import IntervalMarked
namespace LB
open Finset
set_option maxHeartbeats 200000000
set_option linter.unusedSectionVars false

noncomputable def exactIntervalWords (n i:ℕ):Finset (List Bool) := by
  classical
  exact (intervalWords n).filter fun w=>w.length=n∧w.count true=i

theorem mem_exactIntervalWords {n i:ℕ} {w:List Bool}:
    w∈exactIntervalWords n i ↔ w.length=n∧w.count true=i := by
  classical
  simp only [exactIntervalWords,Finset.mem_filter,mem_intervalWords]
  exact ⟨And.right,fun h=>⟨h.1.le,h⟩⟩

def prependWord (b:Bool):List Bool↪List Bool :=
  ⟨List.cons b,fun _ _ h=>(List.cons.inj h).2⟩

@[simp] theorem prependWord_apply (b:Bool) (w:List Bool):prependWord b w=b::w:=rfl

theorem exactIntervalWords_zero_zero:exactIntervalWords 0 0={[]} := by
  ext w
  simp [mem_exactIntervalWords]
  intro h
  subst w
  simp

theorem exactIntervalWords_zero_succ (i:ℕ):exactIntervalWords 0 (i+1)=∅ := by
  ext w
  simp only [mem_exactIntervalWords,Finset.notMem_empty,iff_false]
  rintro ⟨h,wc⟩
  have e:=List.length_eq_zero_iff.mp h
  subst w
  simp at wc

theorem exactIntervalWords_succ_zero (n:ℕ):
    exactIntervalWords (n+1) 0=(exactIntervalWords n 0).map (prependWord false) := by
  ext w
  cases w with
  | nil=>simp [mem_exactIntervalWords,Finset.mem_map ]
  | cons b w=>
    cases b <;> simp [mem_exactIntervalWords,Finset.mem_map]

theorem exactIntervalWords_succ_succ (n i:ℕ):
    exactIntervalWords (n+1) (i+1)=
    ((exactIntervalWords n i).map (prependWord true)) ∪
    ((exactIntervalWords n (i+1)).map (prependWord false)) := by
  ext w
  cases w with
  | nil=>simp [mem_exactIntervalWords,Finset.mem_union,Finset.mem_map ]
  | cons b w=>
    cases b <;> simp [mem_exactIntervalWords,Finset.mem_union,Finset.mem_map]

theorem prepend_disjoint (a b:Finset (List Bool)):
    Disjoint (a.map (prependWord true)) (b.map (prependWord false)) := by
  apply Finset.disjoint_left.mpr
  intro w hw hv
  obtain ⟨u,_,h1⟩:=Finset.mem_map.mp hw
  obtain ⟨v,_,h2⟩:=Finset.mem_map.mp hv
  have h:=h1.trans h2.symm
  simp at h

theorem card_exactIntervalWords (n i:ℕ):(exactIntervalWords n i).card=Nat.choose n i := by
  induction n generalizing i with
  | zero=>
    cases i with
    | zero=>rw [exactIntervalWords_zero_zero];simp
    | succ i=>rw [exactIntervalWords_zero_succ];simp
  | succ n ih=>
    cases i with
    | zero=>rw [exactIntervalWords_succ_zero,Finset.card_map,ih];simp
    | succ i=>
      rw [exactIntervalWords_succ_succ,Finset.card_union_of_disjoint (prepend_disjoint _ _),
        Finset.card_map,Finset.card_map,ih,ih,Nat.choose_succ_succ]

#print axioms card_exactIntervalWords
end LB
