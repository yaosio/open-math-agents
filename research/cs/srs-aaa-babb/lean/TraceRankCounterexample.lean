import Mathlib.Tactic

/- Exact counterexample to any outermost-first prefix-dependent lexicographic
digit ranking of the residue-product preimage graph's 0 edges.
Not a cycle and not a counterexample to termination. -/
namespace TraceRankCounterexample

def emit : List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], z, _ => ([], z)
  | b :: w, z, extra =>
    if b = 2 then emit w ((z + 1) % 3) extra
    else
      let out := emit w 0 0
      (List.replicate ((b + 3 - z) % 3 + extra) 0 ++ [b+1] ++ out.1, out.2)

def lift : List ℕ → List (ℕ × ℕ) → List ℕ × List ℕ
  | w, [] => ([], w)
  | w, (z, extra) :: rest =>
    let out := emit w z extra
    let next := lift out.1 rest
    (out.2 :: next.1, next.2)

def source1 : List ℕ := [0,0,1,0,1,0,1,2,1,1,1,1,1,1,1,2]
def target1 : List ℕ := [0,0,1,0,1,1,0,1,1,0,1,1,0,1,1,0]
def source2 : List ℕ := [0,0,1,0,1,1,0,1,0,0,0,0,0,0,0,0]
def target2 : List ℕ := [0,0,1,0,1,0,1,1,0,1,0,0,0,0,0,0]

theorem first_edge : lift [0] ((0,3) :: ((source1.drop 1).map fun z => (z,0))) =
    (target1,[2]) := by decide +kernel
theorem opposite_edge : lift [0] (source2.map fun z => (z,0)) = (target2,[]) := by
  decide +kernel

def lexBetter (lt : List ℕ → ℕ → ℕ → Prop) (p : List ℕ) :
    List ℕ → List ℕ → Prop
  | a::as, b::bs => if a = b then lexBetter lt (p ++ [a]) as bs else lt p a b
  | _, _ => False

theorem no_prefix_lex_orientation
    (lt : List ℕ → ℕ → ℕ → Prop)
    (asym : ∀ p a b, lt p a b → ¬ lt p b a) :
    ¬ (lexBetter lt [] source1 target1 ∧ lexBetter lt [] source2 target2) := by
  intro h
  have h1 : lt [0,0,1,0,1] 0 1 := by
    simpa [lexBetter,source1,target1] using h.1
  have h2 : lt [0,0,1,0,1] 1 0 := by
    simpa [lexBetter,source2,target2] using h.2
  exact asym _ _ _ h1 h2

#print axioms first_edge
#print axioms opposite_edge
#print axioms no_prefix_lex_orientation
end TraceRankCounterexample
