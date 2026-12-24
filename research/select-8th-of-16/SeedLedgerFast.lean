import CompactSeedFast
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

local instance : Inhabited WordClaim := ⟨⟨0,0,0,0⟩⟩
local instance : Inhabited WordCut := ⟨⟨default,0,0,0⟩⟩

structure SeedBatch (claims : Array WordClaim) (cuts : Array WordCut) where
  log : ℕ
  seeds : List ℕ
  sound : neededCacheCheck (seedCache log claims cuts seeds)=true

def sameClaim (p q : WordClaim) : Bool :=
  decide (p.n=q.n ∧ p.k=q.k ∧ p.b=q.b ∧ p.word=q.word)

theorem sameClaim_eq {p q : WordClaim} (h:sameClaim p q=true) : p=q := by
  cases p; cases q
  simp [sameClaim] at h
  obtain ⟨a,b,c,d⟩:=h
  subst_vars
  rfl

theorem seedCache_lane {claims : Array WordClaim} {cuts : Array WordCut}
    {log : ℕ} {ws : List ℕ} {i w : ℕ} (h:ws[i]?=some w) :
    (seedCache log claims cuts ws).lanes[i]?=some (seedLane claims cuts w) := by
  simp [seedCache,makeCache,h]

structure SeedLink where
  batch : ℕ
  lane : ℕ
  localRef : ℕ

def seedLinkMask {claims : Array WordClaim} {cuts : Array WordCut}
    (bs : Array (SeedBatch claims cuts)) (r : SeedLink) : ℕ :=
  match bs[r.batch]? with
  | none=>0
  | some B=>match B.seeds[r.lane]? with
    | none=>0
    | some w=>seedCover w

def seedLinkCheck {claims : Array WordClaim} {cuts : Array WordCut}
    (L : WordLookup) (bs : Array (SeedBatch claims cuts)) (p : WordClaim)
    (parent : ℕ) (r : SeedLink) : Bool :=
  match bs[r.batch]?,L r.localRef with
  | some B,some q=>
    match B.seeds[r.lane]? with
    | none=>false
    | some w=>
      let G:=cuts[seedCut w]!
      decide (seedParent w=parent ∧ r.lane<2^B.log ∧
        0<p.n ∧ p.n≤16 ∧ 0<G.cut.m ∧ G.cut.m≤16 ∧ q.n=G.cut.m ∧
        p.k-(maskSet p.n G.cut.d).card<G.cut.m ∧
        q.k=(if seedReverse w then G.cut.m-1-(p.k-(maskSet p.n G.cut.d).card) else p.k-(maskSet p.n G.cut.d).card) ∧
        p.b-G.charge-1≤q.b) &&
      sameClaim claims[seedRef w]! q && wordCutCheck p.n p.word p.k p.b G
  | _,_=>false

theorem seedLinkCheck_sound {claims : Array WordClaim} {cuts : Array WordCut}
    {L : WordLookup} {bs : Array (SeedBatch claims cuts)}
    {p : WordClaim} {parent : ℕ} {r : SeedLink}
    (hp:WordLookupSound L) (hparent:claims[parent]! = p)
    (hc:seedLinkCheck L bs p parent r=true)
    (i j : Fin p.n) (hne:i≠j)
    (hbit:(seedLinkMask bs r).testBit (16*i.val+j.val)=true) :
    ∀ a t:Tree p.n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix p.n p.word)) p.k p.b := by
  unfold seedLinkCheck at hc
  split at hc
  · rename_i B q hb hq
    cases hw:B.seeds[r.lane]? with
    | none=>simp [hw] at hc
    | some w=>
      simp only [hw,Bool.and_eq_true,decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hpar,hl,hn,h16,hm,hm16,hqn,hj,hk,hbudget⟩,hsame⟩,hcut⟩:=hc
      have hqdata:=sameClaim_eq hsame
      let G:=cuts[seedCut w]!
      obtain ⟨hB,hla⟩:=neededCacheCheck_sound B.sound
      have ha:=hla r.lane (seedLane claims cuts w) (seedCache_lane hw)
      simp only [LaneRecord.check,decide_eq_true_eq] at ha
      simp only [seedLane] at ha
      obtain ⟨hP,hQ,hS,hT,hE,hCover⟩:=ha
      rw [hpar,hparent] at hP
      rw [hqdata] at hQ
      simp only [seedLinkMask,hb,hw] at hbit
      rw [hCover] at hbit
      exact neededBatchGroup_sound hB hcut hn h16 hm hm16 hl hqn (hp r.localRef q hq) hj hk hbudget
        hP.symm hQ.symm hS.symm hT.symm hE.symm hne hbit
  · contradiction

def seedBranchCheck {claims : Array WordClaim} {cuts : Array WordCut}
    (L : WordLookup) (bs : Array (SeedBatch claims cuts)) (p : WordClaim)
    (parent : ℕ) (groups : List SeedLink)
    (reps : List (Fin p.n×Fin p.n)) (cls : Fin p.n→Fin p.n) (cover : ℕ) : Bool :=
  decide (0<p.b) &&
  sameClaim claims[parent]! p &&
  groups.all (seedLinkCheck L bs p parent) &&
  wordUnionCoverageCheck (wordMatrix p.n p.word) p.k (groups.map (seedLinkMask bs)) reps cls cover

theorem seedBranchCheck_sound {claims : Array WordClaim} {cuts : Array WordCut}
    {L : WordLookup} {bs : Array (SeedBatch claims cuts)} {p : WordClaim}
    {parent : ℕ} {groups : List SeedLink} {reps : List (Fin p.n×Fin p.n)}
    {cls : Fin p.n→Fin p.n} {cover : ℕ}
    (hp:WordLookupSound L) (h:seedBranchCheck L bs p parent groups reps cls cover=true) :
    p.Sound := by
  simp only [seedBranchCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hpos,hpar⟩,hg⟩,hu⟩:=h
  have he:p.b-1+1=p.b:=by omega
  have hf : ∀ w∈groups.map (seedLinkMask bs), ∀ i j:Fin p.n,i≠j →
      w.testBit (16*i.val+j.val)=true →
      ∀ a t:Tree p.n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix p.n p.word)) p.k (p.b-1+1) := by
    intro w hw i j hne hbit
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hw
    rw [he]
    exact seedLinkCheck_sound hp (sameClaim_eq hpar) (hg r hr) i j hne hbit
  simpa only [WordClaim.Sound,he] using wordUnionCoverageCheck_sound hf hu

#print axioms seedBranchCheck_sound
end SelectionProjection.Certificate.WideGeneral
