import PopRankLedger
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

structure ProvedCut (p : WordClaim) where
  data : WordCut
  rank : ℕ
  need : ℕ
  rankSound : rank=p.k-(maskSet p.n data.cut.d).card
  needSound : need=p.b-data.charge-1
  sound : ∀ hn:0<p.n,BlockCutSound hn p.word p.k p.b data

def makeProvedCut (p:WordClaim) (Z:PackedTopo) (G:RankedGeoCut)
    (hn:0<p.n) (h16:p.n≤16) (hZ:packedTopoCheck p.n p.word Z=true)
    (hc:popRankCutCheck p.n p.word p.k p.b Z G=true) : ProvedCut p := by
  have hh:rankedGeoCutCheck p.n p.word p.k p.b Z G=true:=popRankCut_eq Z G h16 ▸ hc
  simp only [rankedGeoCutCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hdata:(sharedCut Z G.base.toWordCut).cut.d=G.base.toWordCut.cut.d:=by
    unfold sharedCut;split <;> rfl
  have hcharge:(sharedCut Z G.base.toWordCut).charge=G.base.toWordCut.charge:=by
    unfold sharedCut;split <;> rfl
  refine ⟨sharedCut Z G.base.toWordCut,G.rank,G.need,?_,?_,?_⟩
  · rw [hdata];exact hh.2.1
  · rw [hcharge];exact hh.2.2
  · intro hn'
    exact sharedWordCutCheck_sound hn' h16 hZ (geoSharedWordCutCheck_sound hn' hh.1)

structure ProvedGroup (p:WordClaim) where
  mask : ℕ
  sound : ∀ i j:Fin p.n,i≠j → mask.testBit (16*i.val+j.val)=true →
    ∀ a t:Tree p.n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix p.n p.word)) p.k p.b

def GroupDataMatches (p q : WordClaim) (G:ProvedCut p) (a:LaneRecord) (log l:ℕ) (rev:Bool) : Prop :=
  0<p.n ∧ p.n≤16 ∧ 0<G.data.cut.m ∧ G.data.cut.m≤16 ∧
  l<2^log ∧ q.n=G.data.cut.m ∧ G.rank<G.data.cut.m ∧
  q.k=(if rev then G.data.cut.m-1-G.rank else G.rank) ∧ G.need≤q.b ∧
  a.P=p.word ∧ a.Q=q.oriented rev ∧ a.kept=G.data.kept ∧
  a.target=2^G.data.cut.m-1 ∧ a.extra=G.data.extra

instance (p q : WordClaim) (G:ProvedCut p) (a:LaneRecord) (log l:ℕ) (rev:Bool) :
    Decidable (GroupDataMatches p q G a log l rev) := by unfold GroupDataMatches; infer_instance

theorem makeProvedGroup_sound (p : WordClaim) (q:CheckedWordClaim) (G:ProvedCut p)
    (B:CheckedDiagonalBatch) (l:ℕ) (a:LaneRecord) (rev:Bool)
    (hLane:B.data.lanes[l]?=some a)
    (hm:GroupDataMatches p q.data G a B.data.base.logSize l rev) : ∀ i j:Fin p.n,i≠j → a.cover.testBit (16*i.val+j.val)=true →
    ∀ a t:Tree p.n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix p.n p.word)) p.k p.b := by
  obtain ⟨hn,h16,hm0,hm16,hl,hqn,hj,hk,hbudget,hP,hQ,hS,hT,hE⟩:=hm
  have hB:=diagonalCacheCheck_sound B.sound
  have ha:=hB.2 l a hLane
  simp only [LaneRecord.check,decide_eq_true_eq] at ha
  obtain ⟨pP,pQ,pS,pT,pE,pC⟩:=ha
  intro i j hne hbit
  have hbit':(laneSlice B.data.base.coverage 256 l).testBit (16*i.val+j.val)=true:=by rwa [←pC]
  rw [G.rankSound] at hj hk
  rw [G.needSound] at hbudget
  exact diagonalBatchGroup_sound_blocks hB.1 hn h16 (G.sound hn) hm0 hm16 hl hqn q.sound hj hk hbudget
    (pP.symm.trans hP) (pQ.symm.trans hQ) (pS.symm.trans hS) (pT.symm.trans hT) (pE.symm.trans hE) hne hbit'

def makeProvedGroup (p : WordClaim) (q:CheckedWordClaim) (G:ProvedCut p)
    (B:CheckedDiagonalBatch) (l:ℕ) (a:LaneRecord) (rev:Bool)
    (hLane:B.data.lanes[l]?=some a)
    (hm:GroupDataMatches p q.data G a B.data.base.logSize l rev) : ProvedGroup p :=
  ⟨a.cover,makeProvedGroup_sound p q G B l a rev hLane hm⟩

theorem checkedDirectGroups_sound (p:WordClaim) (Z:PackedTopo) (pivot:ℕ) (groups:List (ProvedGroup p))
    (words:List ℕ) (cls:Array ℕ) (mode:CoverageMode)
    (hn:0<p.n) (h16:p.n≤16) (hb:0<p.b)
    (hd:groups.map ProvedGroup.mask=words)
    (hc:modeCheck hn p.word p.k Z pivot words (fun i=>pickFin hn cls[i.val]!) mode=true) : p.Sound := by
  have he:p.b-1+1=p.b:=by omega
  have hf:∀ w∈words,∀ i j:Fin p.n,i≠j→w.testBit (16*i.val+j.val)=true→
      ∀ a t:Tree p.n,¬selectsWithin (.cmp i j a t) (rel (wordMatrix p.n p.word)) p.k (p.b-1+1):=by
    intro w hw i j hne hbit
    rw [←hd] at hw
    obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hw
    rw [he]
    exact g.sound i j hne hbit
  simpa only [WordClaim.Sound,he] using modeCheck_sound hn h16 hf hc

def checkedDirectGroups (p:WordClaim) (Z:PackedTopo) (pivot:ℕ) (groups:List (ProvedGroup p))
    (words:List ℕ) (cls:Array ℕ) (mode:CoverageMode)
    (hn:0<p.n) (h16:p.n≤16) (hb:0<p.b)
    (hd:groups.map ProvedGroup.mask=words)
    (hc:modeCheck hn p.word p.k Z pivot words (fun i=>pickFin hn cls[i.val]!) mode=true) : CheckedWordClaim :=
  ⟨p,checkedDirectGroups_sound p Z pivot groups words cls mode hn h16 hb hd hc⟩

#print axioms makeProvedGroup
#print axioms checkedDirectGroups
end SelectionProjection.Certificate.WideGeneral
