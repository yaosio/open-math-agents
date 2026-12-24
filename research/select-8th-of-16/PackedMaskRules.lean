import TwinGeneralCheck
import WordMasks
import TwinFirstCheck
import MaskClassFirst
import PackedOpening
import WordKey
namespace SelectionProjection.Certificate.MaskGeneral

inductive Rule where
  | key (mask e : ℕ)
  | wordKey (pred : Array ℕ) (mask e : ℕ)
  | phi (pred : Array ℕ) (lower upper : List ℕ)
  | reference (R : GeneralRef)
  | twinBranch (reps : Array (ℕ × ℕ)) (picks : Array ℕ) (choices : Array (Bool × GeneralRef))
  | first (reps : Array (ℕ × ℕ)) (picks : Array ℕ) (choices : Array FirstRule)
  | cachedFirst (cuts : Array CutSpec) (reps : Array (ℕ × ℕ)) (picks : Array ℕ) (choices : Array CachedFirstRule)
  | classFirst (cuts : Array CutSpec) (reps : Array (ℕ × ℕ)) (cls : Array ℕ) (picks : Array ℕ) (choices : Array CachedFirstRule)
  | opening (R : GeneralRef) (data : List PackedOpeningStep)
  | rankTwo
  | zero
  deriving Inhabited

def pickFin {n : ℕ} (h : 0 < n) (x : ℕ) : Fin n :=
  ⟨x % n, Nat.mod_lt x h⟩

def step (prior : Array PackedClaim) (c : PackedClaim) (r : Rule) : Bool :=
  if hn : 0 < c.n then
    let P := decode c.n c.rows
    match r with
    | .key mask e => fastKeyCheck P c.k c.b mask (pickFin hn e)
    | .wordKey pred mask e => wordKeyCheck P (fun i => pred[i.val]!) (fun i => c.rows[i.val]!) c.k c.b mask (pickFin hn e)
    | .phi pred lower upper =>
      fastWordPhiCheck P (fun i => pred[i.val]!) (fun i => c.rows[i.val]!) c.k c.b lower upper
    | .reference R => fastGeneralRefCheck prior P c.k c.b R
    | .twinBranch reps picks choices =>
      if c.b = 0 then false else twinGeneralCheck prior P c.k (c.b-1)
        (reps.map fun (i,j) => (pickFin hn i,pickFin hn j))
        (fun i j => picks[i.val*c.n+j.val]!) (fun r => choices[r]!)
    | .first reps picks choices =>
      if c.b = 0 then false else twinFirstCheck prior P c.k (c.b-1)
        (reps.map fun (i,j) => (pickFin hn i,pickFin hn j))
        (fun i j => picks[i.val*c.n+j.val]!) (fun r => choices[r]!)
    | .cachedFirst cuts reps picks choices =>
      if c.b = 0 then false else cachedFirstCheck prior P c.k (c.b-1) cuts
        (reps.map fun (i,j) => (pickFin hn i,pickFin hn j))
        (fun i j => picks[i.val*c.n+j.val]!) (fun r => choices[r]!)
    | .classFirst cuts reps cls picks choices =>
      if c.b = 0 then false else maskClassFirstCheck prior P c.k (c.b-1) cuts
        (reps.map fun (i,j) => (pickFin hn i,pickFin hn j))
        (fun i => pickFin hn cls[i.val]!) (fun i j => picks[i.val*c.n+j.val]!) (fun r => choices[r]!)
    | .opening R data => packedOpeningCheck prior P c.k c.b R data
    | .rankTwo => decide (c.k = 1) && rankTwoCheck P c.b
    | .zero => decide (c.b = 0) && leafNoCheck P c.k
  else false

theorem step_sound (prior : Array PackedClaim) (c : PackedClaim) (r : Rule)
    (hp : ∀ q ∈ prior, q.Sound) (h : step prior c r = true) : c.Sound := by
  by_cases hn : 0 < c.n
  · unfold PackedClaim.Sound
    cases r <;> simp only [step,dif_pos hn] at h
    case key mask e => exact fastKeyCheck_sound h
    case wordKey pred mask e => exact wordKeyCheck_sound h
    case phi pred lower upper => exact fastWordPhiCheck_sound h
    case reference R => exact fastGeneralRefCheck_sound hp h
    case twinBranch reps picks choices =>
      split at h
      · contradiction
      · rename_i hb
        have hh := twinGeneralCheck_sound hp h
        have he : c.b-1+1 = c.b := by omega
        simpa only [he] using hh
    case first reps picks choices =>
      split at h
      · contradiction
      · rename_i hb
        have hh := twinFirstCheck_sound hp h
        have he : c.b-1+1 = c.b := by omega
        simpa only [he] using hh
    case cachedFirst cuts reps picks choices =>
      split at h
      · contradiction
      · rename_i hb
        have hh := cachedFirstCheck_sound hp h
        have he : c.b-1+1 = c.b := by omega
        simpa only [he] using hh
    case classFirst cuts reps cls picks choices =>
      split at h
      · contradiction
      · rename_i hb
        have hh := maskClassFirstCheck_sound hp h
        have he : c.b-1+1 = c.b := by omega
        simpa only [he] using hh
    case opening R data => exact packedOpeningCheck_sound hp h
    case rankTwo =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      rw [h.1]
      exact rankTwoCheck_sound h.2
    case zero =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      rw [h.1]
      exact zero_hard h.2
  · simp [step,hn] at h

def indexedStep (rules : Array Rule) (prior : Array PackedClaim)
    (c : PackedClaim) (rule : ℕ) : Bool :=
  match rules[rule]? with
  | none => false
  | some r => step prior c r

theorem indexedStep_sound (rules : Array Rule) (prior : Array PackedClaim)
    (c : PackedClaim) (rule : ℕ) (hp : ∀ q ∈ prior, q.Sound)
    (h : indexedStep rules prior c rule = true) : c.Sound := by
  unfold indexedStep at h
  split at h
  · contradiction
  · exact step_sound prior c _ hp h

def appendRows (prior : Array PackedClaim) (rows : List (PackedClaim × ℕ)) : Array PackedClaim :=
  rows.foldl (fun a r => a.push r.1) prior

theorem appendRows_sound (prior : Array PackedClaim) (rows : List (PackedClaim × ℕ))
    (hp : ∀ q ∈ prior, q.Sound) (hr : ∀ q ∈ rows, q.1.Sound) :
    ∀ q ∈ appendRows prior rows, q.Sound := by
  induction rows generalizing prior with
  | nil => exact hp
  | cons c cs ih =>
    apply ih (prior.push c.1)
    · intro q hq
      rcases Array.mem_push.mp hq with hq|rfl
      · exact hp q hq
      · exact hr c (by simp)
    · intro q hq
      exact hr q (by simp [hq])

theorem checkedChunk (rules : Array Rule)
    (prior : Array PackedClaim) (rows : List (PackedClaim × ℕ))
    (hp : ∀ q ∈ prior, q.Sound)
    (h : verifyLedger (indexedStep rules) prior rows = true) :
    ∀ q ∈ appendRows prior rows, q.Sound :=
  appendRows_sound prior rows hp
    (verifyLedger_sound (indexedStep rules) (indexedStep_sound rules) prior rows hp h)

#print axioms step_sound
#print axioms checkedChunk
end SelectionProjection.Certificate.MaskGeneral
