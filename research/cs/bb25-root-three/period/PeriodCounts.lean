import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! Stream period counting, independent of the raw machine:
    state 0,1,2 corresponds to tape symbol 1,3,4 respectively.
    false = A and true = B. -/
namespace RootThreePeriod
open scoped BigOperators
abbrev S := ZMod 3

def next (s : S) (b : Bool) : S := if b then s-1 else s+1

def emitted (s : S) (b : Bool) : ℕ×ℕ :=
  if b then (if s=2 then (0,2) else (1,0))
  else (if s=0 then (0,1) else (0,0))

def adv : List Bool → S → S
  | [],s => s
  | b::w,s => adv w (next s b)

def counts : List Bool → S → ℕ×ℕ
  | [],_ => (0,0)
  | b::w,s =>
      let p := emitted s b
      let q := counts w (next s b)
      (p.1+q.1,p.2+q.2)

def drift (w : List Bool) : S := (w.count false : S) - (w.count true : S)

theorem adv_eq (w : List Bool) (s : S) : adv w s = s + drift w := by
  induction w generalizing s with
  | nil => simp [adv,drift]
  | cons b w ih =>
    rw [adv,ih]
    cases b <;> simp [next,drift,List.count_cons] <;> ring

theorem count_three (w : List Bool) :
    (counts w 0).1 + (counts w 1).1 + (counts w 2).1 = 2*w.count true ∧
    (counts w 0).2 + (counts w 1).2 + (counts w 2).2 = w.count false+2*w.count true := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have a0 : next 0 false=1 := by decide
    have a1 : next 1 false=2 := by decide
    have a2 : next 2 false=0 := by decide
    have b0 : next 0 true=2 := by decide
    have b1 : next 1 true=0 := by decide
    have b2 : next 2 true=1 := by decide
    have ne10 : (1:S)≠0 := by decide
    have ne20 : (2:S)≠0 := by decide
    have ne02 : (0:S)≠2 := by decide
    have ne12 : (1:S)≠2 := by decide
    cases b
    · simp only [counts,a0,a1,a2,emitted,ne10,ne20,↓reduceIte,List.count_cons,BEq.rfl] 
      norm_num
      omega
    · simp only [counts,b0,b1,b2,emitted,ne02,ne12,↓reduceIte,List.count_cons,BEq.rfl]
      norm_num
      omega

/-- If A−B is nonzero mod 3, the three repetitions start at all three
states and thus have phase-independent exact counts. -/
theorem cycle_counts (w : List Bool) (s : S) (h : drift w ≠ 0) :
    (counts w s).1+(counts w (adv w s)).1+(counts w (adv w (adv w s))).1=2*w.count true ∧
    (counts w s).2+(counts w (adv w s)).2+(counts w (adv w (adv w s))).2=w.count false+2*w.count true := by
  rw [adv_eq w (adv w s),adv_eq w s]
  have hd : drift w=1 ∨ drift w=2 := (show ∀ d:S, d≠0 → d=1 ∨ d=2 by decide) _ h
  have hs : s=0 ∨ s=1 ∨ s=2 := (show ∀ d:S, d=0∨d=1∨d=2 by decide) s
  have z01 : (0:S)+1=1 := by decide
  have z02 : (0:S)+2=2 := by decide
  have z11 : (1:S)+1=2 := by decide
  have z12 : (1:S)+2=0 := by decide
  have z21 : (2:S)+1=0 := by decide
  have z22 : (2:S)+2=1 := by decide
  have hc := count_three w
  rcases hd with hd|hd <;> rcases hs with hs|hs|hs <;>
    simp only [hd,hs,z01,z02,z11,z12,z21,z22] <;> omega

def emitWord (s : S) (b : Bool) : List Bool :=
  if b then (if s=2 then [true,true] else [false])
  else (if s=0 then [true] else [])

def output : List Bool → S → List Bool
  | [],_ => []
  | b::w,s => emitWord s b ++ output w (next s b)

theorem output_count (w : List Bool) (s : S) :
    (output w s).count false=(counts w s).1 ∧
    (output w s).count true=(counts w s).2 := by
  induction w generalizing s with
  | nil => simp [output,counts]
  | cons b w ih =>
    obtain ⟨ha,hb⟩ := ih (next s b)
    rw [output,counts]
    simp only [List.count_append,ha,hb]
    cases b
    · by_cases hs : s=0 <;> simp [emitWord,emitted,hs]
    · by_cases hs : s=2 <;> simp [emitWord,emitted,hs]

def cycleWord (w : List Bool) (s : S) : List Bool :=
  output w s ++ output w (adv w s) ++ output w (adv w (adv w s))

theorem cycleWord_count (w : List Bool) (s : S) (h : drift w≠0) :
    (cycleWord w s).count false=2*w.count true ∧
    (cycleWord w s).count true=w.count false+2*w.count true := by
  have hc := cycle_counts w s h
  simpa only [cycleWord,List.count_append,(output_count w s).1,(output_count w s).2,
    (output_count w (adv w s)).1,(output_count w (adv w s)).2,
    (output_count w (adv w (adv w s))).1,(output_count w (adv w (adv w s))).2] using hc

theorem cycle_returns (w : List Bool) (s : S) :
    adv w (adv w (adv w s))=s := by
  rw [adv_eq w (adv w (adv w s)),adv_eq w (adv w s),adv_eq w s]
  have h : (3:S)=0 := by decide
  calc s+drift w+drift w+drift w=s+3*drift w := by ring
       _=s := by rw [h,zero_mul,add_zero]

theorem residue_preserved (w : List Bool) (s : S)
    (ha : w.count false%3=2) (hb : w.count true%3=1) :
    (cycleWord w s).count false%3=2 ∧ (cycleWord w s).count true%3=1 := by
  have hd : drift w≠0 := by
    unfold drift
    intro h
    have eq : (w.count false : S) = (w.count true:S) := sub_eq_zero.mp h
    have h1 : (w.count false : S)=2 := by
      rw [←ZMod.natCast_mod (w.count false) 3,ha]
      rfl
    have h2 : (w.count true : S)=1 := by
      rw [←ZMod.natCast_mod (w.count true) 3,hb]
      rfl
    rw [h1,h2] at eq
    exact (show (2:S)≠1 by decide) eq
  obtain ⟨a,b⟩ := cycleWord_count w s hd
  rw [a,b]
  omega

def rot (w : List Bool) (k : ℕ) : List Bool := w.drop k ++ w.take k

theorem rot_count (w : List Bool) (k : ℕ) (b : Bool) :
    (rot w k).count b=w.count b := by
  have h := congrArg (List.count b) (List.take_append_drop k w)
  simp only [List.count_append] at h
  unfold rot
  rw [List.count_append,Nat.add_comm,h]

/-- The exact period-count recurrence is independent of phase and of which
state is chosen for each new transducer. -/
theorem recurrence (u : ℕ→List Bool) (r : ℕ→ℕ) (s : ℕ→S)
    (hA : (u 0).count false%3=2) (hB : (u 0).count true%3=1)
    (h : ∀ j, u (j+1) = cycleWord (rot (u j) (r j)) (s j)) :
    ∀ j, (u j).count false%3=2 ∧ (u j).count true%3=1 ∧
      (u (j+1)).count false=2*(u j).count true ∧
      (u (j+1)).count true=(u j).count false+2*(u j).count true := by
  have res : ∀ j, (u j).count false%3=2 ∧ (u j).count true%3=1 := by
    intro j
    induction j with
    | zero => exact ⟨hA,hB⟩
    | succ j ih =>
      rw [h]
      apply residue_preserved
      · simpa only [rot_count] using ih.1
      · simpa only [rot_count] using ih.2
  intro j
  have ⟨ha,hb⟩ := res j
  refine ⟨ha,hb,?_⟩
  rw [h]
  have hd : drift (rot (u j) (r j))≠0 := by
    unfold drift
    rw [rot_count,rot_count]
    intro hh
    have eq : ((u j).count false:S)=((u j).count true:S) := sub_eq_zero.mp hh
    rw [←ZMod.natCast_mod ((u j).count false) 3,ha,←ZMod.natCast_mod ((u j).count true) 3,hb] at eq
    exact (show (2:S)≠1 by decide) eq
  simpa only [rot_count] using cycleWord_count (rot (u j) (r j)) (s j) hd

/-- The initial seven-cell prefix 4114341 before the last cell:
the first 4 maps alternating BA to all B; first 1 turns B into ABBA,
second 1 maps ABBA to BAA with zero drift input. -/
theorem initial4 : output [true,false] 2 = [true,true] ∧ adv [true,false] 2=2 := by decide

theorem initial1 : cycleWord [true] 0=[false,true,true,false] := by decide

theorem initial2 :
    output [false,true,true,false] 0=[true,false,false] ∧
    adv [false,true,true,false] 0=0 := by decide

def initialPeriod : List Bool :=
  cycleWord (cycleWord (cycleWord (cycleWord [true,false,false] 2) 1) 2) 0

theorem initialCounts :
    initialPeriod.count false=56 ∧ initialPeriod.count true=76 := by decide

#print axioms initialCounts
#print axioms recurrence
#print axioms cycleWord_count
#print axioms cycle_returns
#print axioms residue_preserved
#print axioms adv_eq
#print axioms count_three
#print axioms cycle_counts
end RootThreePeriod
