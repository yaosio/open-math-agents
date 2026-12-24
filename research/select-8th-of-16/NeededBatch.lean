import WideBatchGroup
namespace SelectionProjection.Certificate.WideGeneral

/-- Claim only the comparison bits actually used in the proof. The
verified wide relation may cover more queries; no redundant coverage
data need appear in the certificate. -/
def neededCheck (B : WideBatch) : Bool :=
  B.routes.all (wideStageValid B.logSize) &&
  wideSetRangeCheck B.WS B.WT B.logSize B.routes &&
  decide (B.renamed=wideRouteDirect B.WQ B.logSize B.routes) &&
  (let A:=B.WP&&&wideRect B.WS B.WS B.logSize
   decide (A&&&B.renamed=A)) &&
  decide (B.coverage&&&
    (((B.renamed|||wideTranspose B.renamed B.logSize)&&&
      wideRect B.WS B.WS B.logSize)|||B.WE)=B.coverage)

def fullCover (B : WideBatch) : WideBatch :=
  { B with coverage:=((B.renamed|||wideTranspose B.renamed B.logSize)&&&
      wideRect B.WS B.WS B.logSize)|||B.WE }

theorem neededCheck_sound {B : WideBatch} (h:neededCheck B=true) :
    (fullCover B).check=true ∧ B.coverage&&&(fullCover B).coverage=B.coverage := by
  simp only [neededCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hv,hr⟩,hq⟩,hi⟩,hc⟩:=h
  constructor
  · unfold fullCover WideBatch.check
    dsimp
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨hv,hr⟩,hq⟩,hi⟩,True.intro⟩
  · exact hc

theorem neededBatchGroup_sound {B : WideBatch} {q : WordClaim}
    {n P k b l : ℕ} {G : WordCut} {rev : Bool}
    (hB:neededCheck B=true) (hC:wordCutCheck n P k b G=true)
    (hn:0<n) (h16:n≤16) (hm:0<G.cut.m) (hm16:G.cut.m≤16)
    (hl:l<2^B.logSize) (hqN:q.n=G.cut.m) (hq:q.Sound)
    (hj:k-(maskSet n G.cut.d).card<G.cut.m)
    (hk:q.k=(if rev then G.cut.m-1-(k-(maskSet n G.cut.d).card) else k-(maskSet n G.cut.d).card))
    (hb:b-G.charge-1≤q.b)
    (hp:laneSlice B.WP 256 l=P)
    (hqword:laneSlice B.WQ 256 l=q.oriented rev)
    (hs:laneSlice B.WS 256 l=G.kept)
    (ht:laneSlice B.WT 256 l=2^G.cut.m-1)
    (he:laneSlice B.WE 256 l=G.extra)
    {i j : Fin n} (hne:i≠j)
    (hc:(laneSlice B.coverage 256 l).testBit (16*i.val+j.val)=true):
    ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k b := by
  obtain ⟨hb',hsub⟩:=neededCheck_sound hB
  have hsub':=lane_and_inclusion (width:=256) (l:=l) hsub
  have hcov:=(and_eq_left_iff_bits _ _).mp hsub' _ hc
  exact wideBatchGroup_sound (B:=fullCover B) (rev:=rev) hb' hC hn h16 hm hm16
    hl hqN hq hj hk hb hp hqword hs ht he hne hcov

#print axioms neededBatchGroup_sound
end SelectionProjection.Certificate.WideGeneral
