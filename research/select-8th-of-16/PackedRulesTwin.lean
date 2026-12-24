import PackedLedger
import WordMasks
import TwinPairCheck
namespace SelectionProjection.Certificate.Twin

structure PackedRef where
  side : Bool
  index : ℕ
  permutation : Array ℕ
  deriving Inhabited

inductive PackedRuleTwin where
  | key (mask e : ℕ)
  | phi (pred : Array ℕ) (lower upper : List ℕ)
  | branch (choices : Array PackedRef)
  | twinBranch (reps : Array (ℕ × ℕ)) (picks : Array ℕ) (choices : Array PackedRef)
  | rankTwo
  | zero
  deriving Inhabited

def pickFin {n : ℕ} (h : 0 < n) (x : ℕ) : Fin n :=
  ⟨x % n, Nat.mod_lt x h⟩

def PackedRef.unpack {n : ℕ} (r : PackedRef) (h : 0 < n) : Bool × Reference n :=
  (r.side,r.index,fun i => pickFin h r.permutation[i.val]!)

def choicesAt {n : ℕ} (h : 0 < n) (cs : Array PackedRef)
    (i j : Fin n) : Bool × Reference n :=
  (cs[i.val*n+j.val]!).unpack h

def packedStep (prior : Array PackedClaim) (c : PackedClaim) (r : PackedRuleTwin) : Bool :=
  if hn : 0 < c.n then
    let P := decode c.n c.rows
    match r with
    | .key mask e => fastKeyCheck P c.k c.b mask (pickFin hn e)
    | .phi pred lower upper =>
      wordPhiCheck P (fun i => pred[i.val]!) (fun i => c.rows[i.val]!) c.k c.b lower upper
    | .branch choices =>
      if c.b = 0 then false else branchRefCheck prior P c.k (c.b-1) (choicesAt hn choices)
    | .twinBranch reps picks choices =>
      if c.b = 0 then false else twinBranchCheck prior P c.k (c.b-1)
        (reps.map fun (i,j) => (pickFin hn i,pickFin hn j))
        (fun i j => picks[i.val*c.n+j.val]!) (fun r => choices[r]!.unpack hn)
    | .rankTwo => decide (c.k = 1) && rankTwoCheck P c.b
    | .zero => decide (c.b = 0) && leafNoCheck P c.k
  else false

theorem packedStep_sound (prior : Array PackedClaim) (c : PackedClaim) (r : PackedRuleTwin)
    (hp : ∀ q ∈ prior, q.Sound) (h : packedStep prior c r = true) : c.Sound := by
  by_cases hn : 0 < c.n
  · unfold PackedClaim.Sound
    cases r <;> simp only [packedStep,dif_pos hn] at h
    case key mask e => exact fastKeyCheck_sound h
    case phi pred lower upper => exact wordPhiCheck_sound h
    case branch choices =>
      split at h
      · contradiction
      · rename_i hb
        have hh := branchRefCheck_sound hp h
        have he : c.b-1+1 = c.b := by omega
        simpa only [he] using hh
    case twinBranch reps picks choices =>
      split at h
      · contradiction
      · rename_i hb
        have hh := twinBranchCheck_sound hp h
        have he : c.b-1+1 = c.b := by omega
        simpa only [he] using hh
    case rankTwo =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      rw [h.1]
      exact rankTwoCheck_sound h.2
    case zero =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      rw [h.1]
      exact zero_hard h.2
  · simp [packedStep,hn] at h

/-- A whole certificate may use an indexed rule table, not a separate Lean
theorem per state. Each reference is checked against the preceding array. -/
def indexedStep (rules : Array PackedRuleTwin) (prior : Array PackedClaim)
    (c : PackedClaim) (rule : ℕ) : Bool :=
  match rules[rule]? with
  | none => false
  | some r => packedStep prior c r

theorem indexedStep_sound (rules : Array PackedRuleTwin) (prior : Array PackedClaim)
    (c : PackedClaim) (rule : ℕ) (hp : ∀ q ∈ prior, q.Sound)
    (h : indexedStep rules prior c rule = true) : c.Sound := by
  unfold indexedStep at h
  split at h
  · contradiction
  · exact packedStep_sound prior c _ hp h

theorem checkedLedger (rules : Array PackedRuleTwin)
    (rows : List (PackedClaim × ℕ)) (h : verifyLedger (indexedStep rules) #[] rows = true) :
    ∀ q ∈ rows, q.1.Sound :=
  verifyLedger_sound (indexedStep rules) (indexedStep_sound rules) #[] rows
    (by simp) h

#print axioms packedStep_sound
#print axioms checkedLedger
end SelectionProjection.Certificate.Twin
