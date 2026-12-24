import WideBatchGroup
import GroupedLedger
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

abbrev WordLookup := ℕ → Option WordClaim
abbrev BatchLookup := ℕ → Option WideBatch

def WordLookupSound (L : WordLookup) : Prop := ∀ i q,L i=some q  →  q.Sound
def BatchLookupSound (L : BatchLookup) : Prop := ∀ i B,L i=some B  →  B.check=true

structure GroupLink where
  batch : ℕ
  lane : ℕ
  cut : ℕ
  ref : ℕ
  reverse : Bool
  deriving Inhabited

def wordLinkMask (BL : BatchLookup) (r : GroupLink) : ℕ :=
  match BL r.batch with
  | none=>0
  | some B=>laneSlice B.coverage 256 r.lane

def wordLinkCheck (L : WordLookup) (BL : BatchLookup)
    (n P k b : ℕ) (cuts : Array WordCut) (r : GroupLink) : Bool :=
  match cuts[r.cut]?,L r.ref,BL r.batch with
  | some G,some q,some B =>
    decide (0<n ∧ n≤16 ∧ 0<G.cut.m ∧ G.cut.m≤16 ∧
      r.lane<2^B.logSize ∧ q.n=G.cut.m ∧
      k-(maskSet n G.cut.d).card<G.cut.m ∧
      q.k=(if r.reverse then G.cut.m-1-(k-(maskSet n G.cut.d).card) else k-(maskSet n G.cut.d).card) ∧
      b-G.charge-1≤q.b ∧ laneSlice B.WP 256 r.lane=P ∧
      laneSlice B.WQ 256 r.lane=q.oriented r.reverse ∧
      laneSlice B.WS 256 r.lane=G.kept ∧
      laneSlice B.WT 256 r.lane=2^G.cut.m-1 ∧ laneSlice B.WE 256 r.lane=G.extra)
  | _,_,_=>false

theorem wordLinkCheck_sound {L : WordLookup} {BL : BatchLookup}
    {n P k b : ℕ} {cuts : Array WordCut} {r : GroupLink}
    (hp : WordLookupSound L) (hB : BatchLookupSound BL)
    (hC : ∀ G∈cuts,wordCutCheck n P k b G=true)
    (hc : wordLinkCheck L BL n P k b cuts r=true)
    (i j : Fin n) (hne:i≠j)
    (hbit:(wordLinkMask BL r).testBit (16*i.val+j.val)=true) :
    ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k b := by
  unfold wordLinkCheck at hc
  split at hc
  · rename_i G q B hg hq hb
    simp only [decide_eq_true_eq] at hc
    obtain ⟨hn,h16,hm,hm16,hl,hqn,hj,hk,hbudget,hpword,hqword,hs,ht,he⟩:=hc
    have hcut:=hC G (Array.mem_iff_getElem?.mpr ⟨r.cut,hg⟩)
    have hb' := hB r.batch B hb
    have hq' := hp r.ref q hq
    simp only [wordLinkMask,hb] at hbit
    exact wideBatchGroup_sound hb' hcut hn h16 hm hm16 hl hqn hq' hj hk hbudget
      hpword hqword hs ht he hne hbit
  · contradiction

def wordBatchBranchCheck {n : ℕ} (L : WordLookup) (BL : BatchLookup)
    (P k b : ℕ) (cuts : Array WordCut) (groups : List GroupLink)
    (reps : List (Fin n×Fin n)) (cls : Fin n → Fin n) (cover : ℕ) : Bool :=
  decide (0<b) &&
  cuts.toList.all (wordCutCheck n P k b) &&
  groups.all (wordLinkCheck L BL n P k b cuts) &&
  wordUnionCoverageCheck (wordMatrix n P) k (groups.map (wordLinkMask BL)) reps cls cover

theorem wordBatchBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : BatchLookup}
    {P k b : ℕ} {cuts : Array WordCut} {groups : List GroupLink}
    {reps : List (Fin n×Fin n)} {cls : Fin n → Fin n} {cover : ℕ}
    (hp:WordLookupSound L) (hb:BatchLookupSound BL)
    (h:wordBatchBranchCheck L BL P k b cuts groups reps cls cover=true) :
    Hard (wordMatrix n P) k b := by
  simp only [wordBatchBranchCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hpos,hcuts⟩,hg⟩,hu⟩:=h
  have hc:∀ C∈cuts,wordCutCheck n P k b C=true := by simpa using hcuts
  have he:b-1+1=b:=by omega
  have hf : ∀ w∈groups.map (wordLinkMask BL), ∀ i j:Fin n,i≠j  → 
      w.testBit (16*i.val+j.val)=true  → 
      ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k (b-1+1) := by
    intro w hw i j hne hbit
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hw
    rw [he]
    exact wordLinkCheck_sound hp hb hc (hg r hr) i j hne hbit
  simpa only [he] using wordUnionCoverageCheck_sound hf hu

def toPacked (q : WordClaim) : PackedClaim :=
  ⟨q.n,q.k,q.b,wordRows q.n q.word⟩
theorem toPacked_sound {q : WordClaim} (hn:q.n≤16) :
    (toPacked q).Sound=q.Sound := by
  unfold toPacked PackedClaim.Sound WordClaim.Sound
  rw [wordRows_eq hn]

inductive WordRule where
  | other (r : Rule)
  | grouped (cuts : Array WordCut) (groups : List GroupLink) (reps : List (ℕ×ℕ))
      (classes : Array ℕ) (cover : ℕ)
  deriving Inhabited

def checkedWordLookup (L : WordLookup) : ClaimLookup :=
  fun i=>do
    let q←L i
    if q.n≤16 then some (toPacked q) else none

theorem checkedWordLookup_sound {L : WordLookup} (hp : WordLookupSound L) :
    LookupSound (checkedWordLookup L) := by
  intro i q h
  unfold checkedWordLookup at h
  cases he:L i with
  | none => simp [he] at h
  | some w =>
    rw [he] at h
    change (if w.n≤16 then some (toPacked w) else none)=some q at h
    by_cases hn:w.n≤16
    · simp [hn] at h
      subst q
      rw [toPacked_sound hn]
      exact hp _ _ he
    · simp [hn] at h

def lookupStep (L : WordLookup) (BL : BatchLookup) (c : WordClaim) (r : WordRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r => GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped cuts groups reps classes cover =>
      wordBatchBranchCheck L BL c.word c.k c.b cuts groups
        (reps.map (fun (i,j)=>(pickFin hn i,pickFin hn j)))
        (fun i=>pickFin hn classes[i.val]!) cover
  else false

theorem lookupStep_sound (L : WordLookup) (BL : BatchLookup) (c : WordClaim) (r : WordRule)
    (hp:WordLookupSound L) (hb:BatchLookupSound BL) (h:lookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [lookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r =>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped cuts groups reps cls cover =>
      exact wordBatchBranchCheck_sound hp hb h
  · simp [lookupStep,hn] at h

def checkAt (L : WordLookup) (BL : BatchLookup) (R : ℕ → Option WordRule) (i : ℕ) : Bool :=
  match L i,R i with
  | some c,some r=>lookupStep (fun j=>if j<i then L j else none) BL c r
  | _,_=>false

theorem checkAt_sound (L : WordLookup) (BL : BatchLookup) (R : ℕ → Option WordRule) (N : ℕ)
    (hb:BatchLookupSound BL)
    (h : ∀ i<N,checkAt L BL R i=true) : ∀ i<N,∀ c,L i=some c → c.Sound := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi c hc
    have hh:=h i hi
    unfold checkAt at hh
    rw [hc] at hh
    cases hr:R i with
    | none=>simp [hr] at hh
    | some r =>
      simp only [hr] at hh
      apply lookupStep_sound _ _ _ _ _ hb hh
      intro j d hd
      by_cases hj:j<i
      · exact ih j hj (hj.trans hi) d (by simpa [hj] using hd)
      · simp [hj] at hd

theorem checkRange_sound (L : WordLookup) (BL : BatchLookup) (R : ℕ → Option WordRule) (N : ℕ)
    (hb:BatchLookupSound BL) (h:(List.range' 0 N).all (checkAt L BL R)=true):
    ∀ i<N,∀ c,L i=some c → c.Sound := by
  apply checkAt_sound L BL R N hb
  intro i hi
  exact List.all_eq_true.mp h i (by simp [List.mem_range',hi])

#print axioms checkRange_sound
end SelectionProjection.Certificate.WideGeneral
