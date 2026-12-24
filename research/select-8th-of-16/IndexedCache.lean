import RankedGeoLedger
import MakeDiagonalCache
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

local instance : Inhabited WordCut := ⟨⟨default,0,0,0⟩⟩
local instance : Inhabited WordClaim := ⟨⟨0,0,0,0⟩⟩

def indexedSameClaim (p q : WordClaim) : Bool :=
  decide (p.n=q.n ∧ p.k=q.k ∧ p.b=q.b ∧ p.word=q.word)

theorem indexedSameClaim_eq {p q : WordClaim} (h:indexedSameClaim p q=true) : p=q := by
  cases p;cases q
  simp [indexedSameClaim] at h
  obtain ⟨a,b,c,d⟩:=h
  subst_vars
  rfl

structure IndexedLane where
  parent : ℕ
  ref : ℕ
  cut : ℕ
  reverse : Bool
  cover : ℕ

/-- The lane is derived directly from the proof's pure data tables.
No copy of the parent or referred relation is stored in the lane. -/
def indexedLane (claims : Array WordClaim) (cuts : Array WordCut) (r : IndexedLane) : LaneRecord :=
  let p:=claims[r.parent]!
  let q:=claims[r.ref]!
  let G:=cuts[r.cut]!
  ⟨p.word,q.oriented r.reverse,G.kept,2^G.cut.m-1,G.extra,r.cover⟩

def indexedCache (claims : Array WordClaim) (cuts : Array WordCut) (log : ℕ)
    (routes : DirectRoute) (renamed : ℕ) (indices : Array IndexedLane) : CachedWideBatch :=
  makeCache log routes renamed (indices.map (indexedLane claims cuts))

theorem indexedCache_lane {claims : Array WordClaim} {cuts : Array WordCut}
    {log : ℕ} {routes : DirectRoute} {renamed : ℕ} {indices : Array IndexedLane}
    {i : ℕ} {r : IndexedLane} (h:indices[i]?=some r) :
    (indexedCache claims cuts log routes renamed indices).lanes[i]?=some (indexedLane claims cuts r) := by
  simp [indexedCache,makeCache,h]

structure IndexedBatch (claims : Array WordClaim) (cuts : Array WordCut) where
  log : ℕ
  routes : DirectRoute
  renamed : ℕ
  indices : Array IndexedLane
  sound : diagonalCacheCheck (indexedCache claims cuts log routes renamed indices)=true

structure IndexedLink where
  batch : ℕ
  lane : ℕ
  localRef : ℕ

def indexedLinkMask {claims : Array WordClaim} {cuts : Array WordCut}
    (bs : Array (IndexedBatch claims cuts)) (r : IndexedLink) : ℕ :=
  match bs[r.batch]? with
  | none=>0
  | some B=>match B.indices[r.lane]? with
    | none=>0
    | some a=>a.cover

def indexedLinkCheck {claims : Array WordClaim} {cuts : Array WordCut}
    (L : WordLookup) (bs : Array (IndexedBatch claims cuts)) (p : WordClaim)
    (parent : ℕ) (cutIds : List ℕ) (r : IndexedLink) : Bool :=
  match bs[r.batch]?,L r.localRef with
  | some B,some q=>
    match B.indices[r.lane]? with
    | none=>false
    | some a=>
      match cuts[a.cut]? with
      | none=>false
      | some G=>
        decide (a.parent=parent ∧ a.cut∈cutIds ∧ r.lane<2^B.log ∧
          0<p.n ∧ p.n≤16 ∧ 0<G.cut.m ∧ G.cut.m≤16 ∧ q.n=G.cut.m ∧
          p.k-(maskSet p.n G.cut.d).card<G.cut.m ∧
          q.k=(if a.reverse then G.cut.m-1-(p.k-(maskSet p.n G.cut.d).card) else p.k-(maskSet p.n G.cut.d).card) ∧
          p.b-G.charge-1≤q.b) &&
        indexedSameClaim claims[a.ref]! q
  | _,_=>false

theorem indexedLinkCheck_sound {claims : Array WordClaim} {cuts : Array WordCut}
    {L : WordLookup} {bs : Array (IndexedBatch claims cuts)}
    {p : WordClaim} {parent : ℕ} {cutIds : List ℕ} {r : IndexedLink}
    (hp:WordLookupSound L) (hparent:claims[parent]! = p)
    (hCuts:∀ i∈cutIds,∀ G,cuts[i]?=some G→∀ hn:0<p.n,BlockCutSound hn p.word p.k p.b G)
    (hc:indexedLinkCheck L bs p parent cutIds r=true)
    (i j : Fin p.n) (hne:i≠j)
    (hbit:(indexedLinkMask bs r).testBit (16*i.val+j.val)=true) :
    ∀ a t:Tree p.n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix p.n p.word)) p.k p.b := by
  unfold indexedLinkCheck at hc
  split at hc
  · rename_i B q hb hq
    cases hw:B.indices[r.lane]? with
    | none=>simp [hw] at hc
    | some a=>
      cases hG:cuts[a.cut]? with
      | none=>simp [hw,hG] at hc
      | some G=>
        simp only [hw,hG,Bool.and_eq_true,decide_eq_true_eq] at hc
        obtain ⟨⟨hpar,hmem,hl,hn,h16,hm,hm16,hqn,hj,hk,hbudget⟩,hsame⟩:=hc
        have hqdata:=indexedSameClaim_eq hsame
        obtain ⟨hB,hla⟩:=diagonalCacheCheck_sound B.sound
        have ha:=hla r.lane (indexedLane claims cuts a) (indexedCache_lane hw)
        simp only [LaneRecord.check,decide_eq_true_eq] at ha
        have hget:cuts[a.cut]! = G := by
          obtain ⟨hbound,he⟩:=Array.getElem?_eq_some_iff.mp hG
          rw [getElem!_pos cuts a.cut hbound,he]
        simp only [indexedLane,hget] at ha
        obtain ⟨hP,hQ,hS,hT,hE,hCover⟩:=ha
        rw [hpar,hparent] at hP
        rw [hqdata] at hQ
        simp only [indexedLinkMask,hb,hw] at hbit
        rw [hCover] at hbit
        exact diagonalBatchGroup_sound_blocks hB hn h16 (hCuts a.cut hmem G hG hn) hm hm16
          hl hqn (hp r.localRef q hq) hj hk hbudget hP.symm hQ.symm hS.symm hT.symm hE.symm hne hbit
  · contradiction

#print axioms indexedLinkCheck_sound
end SelectionProjection.Certificate.WideGeneral
