import Mathlib.Tactic

namespace BB6Tape
inductive Q where | A | B | C | D | E | F deriving DecidableEq, Repr
open Q
abbrev Bits := List Bool
structure Config where
  l : Bits
  q : Q
  r : Bits
  deriving DecidableEq, Repr

def first : Bits → Bool
  | [] => false
  | b :: _ => b
def rest : Bits → Bits
  | [] => []
  | _ :: t => t
def moveR (c : Config) (b : Bool) (q : Q) : Config :=
  ⟨b :: c.l,q,rest c.r⟩
def moveL (c : Config) (b : Bool) (q : Q) : Config :=
  ⟨rest c.l,q,first c.l :: b :: rest c.r⟩
def step (c : Config) : Option Config :=
  match c.q, first c.r with
  | A,false => some (moveR c true B)
  | A,true => some (moveL c true D)
  | B,false => some (moveR c true C)
  | B,true => some (moveR c false B)
  | C,false => some (moveL c true A)
  | C,true => some (moveR c true C)
  | D,false => some (moveL c true E)
  | D,true => some (moveL c false A)
  | E,false => some (moveL c true F)
  | E,true => none
  | F,false => some (moveL c true C)
  | F,true => none

def run : Nat → Config → Option Config
  | 0,c => some c
  | n+1,c => (step c).bind (run n)

@[simp] theorem run_zero (c : Config) : run 0 c = some c := rfl
@[simp] theorem run_succ (n : Nat) (c : Config) :
    run (n+1) c = (step c).bind (run n) := rfl

theorem run_add (m n : Nat) (c : Config) :
    run (m+n) c = (run m c).bind (run n) := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [run_succ]
    cases h : step c with
    | none => rfl
    | some x => simp [ih]

/-- Left trailing-one digit, exactly five steps. Holds with arbitrary tails. -/
theorem carry_left (l r : Bits) (b : Bool) :
    run 5 ⟨false::false::false::true::b::l,D,false::r⟩ =
    some ⟨l,D,b::true::true::true::true::true::r⟩ := by rfl

/-- Encounter a left zero digit and start the right-going B scan. -/
theorem carry_stop (l r : Bits) :
    run 5 ⟨false::false::false::false::l,D,false::r⟩ =
    some ⟨true::l,B,true::true::true::true::r⟩ := by rfl

theorem replicate_slide (n : Nat) (b : Bool) (l : Bits) :
    List.replicate n b ++ b::l = b :: (List.replicate n b ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, List.cons_append] using congrArg (List.cons b) ih

/-- A right run of ones is cleared by B, with exact step count. -/
theorem scanB (n : Nat) (l r : Bits) :
    run n ⟨l,B,List.replicate n true ++ r⟩ =
    some ⟨List.replicate n false ++ l,B,r⟩ := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, run_succ]
    change run n ⟨false::l,B,List.replicate n true ++ r⟩ = _
    rw [ih]
    congr 1
    rw [replicate_slide]

/-- C preserves a run of ones while scanning to the right. -/
theorem scanC (n : Nat) (l r : Bits) :
    run n ⟨l,C,List.replicate n true ++ r⟩ =
    some ⟨List.replicate n true ++ l,C,r⟩ := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, run_succ]
    change run n ⟨true::l,C,List.replicate n true ++ r⟩ = _
    rw [ih]
    congr 1
    rw [replicate_slide]

/-- A/D backscan: two transitions convert a left pair of ones to 01
(note the right tail begins with the head). -/
theorem scanDA (l r : Bits) :
    run 2 ⟨true::true::l,D,true::r⟩ =
    some ⟨l,D,true::true::false::r⟩ := by rfl

end BB6Tape
#print axioms BB6Tape.carry_left
#print axioms BB6Tape.carry_stop
#print axioms BB6Tape.scanB
#print axioms BB6Tape.scanC
#print axioms BB6Tape.scanDA
