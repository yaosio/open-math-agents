import CachedTransposeMasks
namespace SelectionProjection.Certificate.WideGeneral

/-- Force the ripple-carry pair once before reusing its carry. -/
def planeAddAuxStrict (A B width carry:ℕ):ℕ→ℕ×ℕ
  | 0=>(0,carry)
  | n+1=>
    match planeAddAuxStrict A B width carry n with
    | (s,c)=>strictNat s fun s=>strictNat c fun c=>
      strictNat (laneSlice A width n) fun a=>
      strictNat (laneSlice B width n) fun b=>
      strictNat (a^^^b) fun v=>
        (s|||((v^^^c)<<<(width*n)),(a&&&b)|||(v&&&c))

theorem planeAddAuxStrict_eq (A B width carry n:ℕ):
    planeAddAuxStrict A B width carry n=planeAddAux A B width carry n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [planeAddAuxStrict,ih,planeAddAux]
    cases planeAddAux A B width carry n
    simp [strictNat_eq]

def planeAddStrictCheck (A B C width n:ℕ):Bool :=
  match planeAddAuxStrict A B width 0 n with
  | (s,c)=>strictNat s fun s=>strictNat c fun c=>decide (s=C ∧ c=0)

theorem planeAddStrictCheck_eq (A B C width n:ℕ):
    planeAddStrictCheck A B C width n=planeAddCheck A B C width n := by
  simp only [planeAddStrictCheck,planeAddAuxStrict_eq,planeAddCheck]
  cases planeAddAux A B width 0 n
  simp [strictNat_eq]

def planePopStrict (A width:ℕ):ℕ→ℕ
  | 0=>0
  | n+1=>strictNat (planePopStrict A width n) fun s=>
    (planeAddAuxStrict s (laneSlice A width n) width 0 5).1

theorem planePopStrict_eq (A width n:ℕ):
    planePopStrict A width n=planePop A width n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [planePopStrict,planePop,planeAddAuxStrict_eq,strictNat_eq,ih]

#print axioms planePopStrict_eq
end SelectionProjection.Certificate.WideGeneral
