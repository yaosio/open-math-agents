import FastBlockZeroCut
import TopoUnionCoverage
import PureChunkLedger
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset
def topoLeafLinkCheck (L : WordLookup) (BL : CacheLookup)
    (n P k b : ℕ) (cuts : Array WordCut) (r : GroupLink) : Bool :=
  match cuts[r.cut]?,L r.ref,BL r.batch with
  | some G,some q,some B =>
    match B.lanes[r.lane]? with
    | none=>false
    | some a=>
      decide (0<n ∧ n≤16 ∧ 0<G.cut.m ∧ G.cut.m≤16 ∧
        r.lane<2^B.base.logSize ∧ q.n=G.cut.m ∧
        k-(maskSet n G.cut.d).card<G.cut.m ∧
        q.k=(if r.reverse then G.cut.m-1-(k-(maskSet n G.cut.d).card) else k-(maskSet n G.cut.d).card) ∧
        b-G.charge-1≤q.b ∧ a.P=P ∧ a.Q=q.oriented r.reverse ∧
        a.kept=G.kept ∧ a.target=2^G.cut.m-1 ∧ a.extra=G.extra)
  | _,_,_=>false

theorem topoLeafLinkCheck_sound {L : WordLookup} {BL : CacheLookup}
    {n P k b : ℕ} {cuts : Array WordCut} {r : GroupLink}
    (hp : WordLookupSound L) (hB : CacheLookupSound BL)
    (hC : ∀ G∈cuts,fastBlockWordCutCheck n P k b G=true)
    (hc : topoLeafLinkCheck L BL n P k b cuts r=true)
    (i j : Fin n) (hne:i≠j)
    (hbit:(cachedLinkMask BL r).testBit (16*i.val+j.val)=true) :
    ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k b := by
  unfold topoLeafLinkCheck at hc
  split at hc
  · rename_i G q B hg hq hb
    cases ha:B.lanes[r.lane]? with
    | none=>simp [ha] at hc
    | some a=>
      simp only [ha,decide_eq_true_eq] at hc
      obtain ⟨hn,h16,hm,hm16,hl,hqn,hj,hk,hbudget,hpword,hqword,hs,ht,he⟩:=hc
      have hcut:=fastBlockWordCutCheck_sound hn h16 (hC G (Array.mem_iff_getElem?.mpr ⟨r.cut,hg⟩))
      obtain ⟨hb',hla⟩:=CachedWideBatch.check_sound (hB r.batch B hb)
      have hla':=hla r.lane a ha
      simp only [LaneRecord.check,decide_eq_true_eq] at hla'
      obtain ⟨hP,hQ,hS,hT,hE,hCover⟩:=hla'
      have hq' := hp r.ref q hq
      simp only [cachedLinkMask,hb,ha,hCover] at hbit
      exact wideBatchGroup_sound_blocks hb' hn h16 hcut hm hm16 hl hqn hq' hj hk hbudget
        (hP.symm.trans hpword) (hQ.symm.trans hqword) (hS.symm.trans hs)
        (hT.symm.trans ht) (hE.symm.trans he) hne hbit
  · contradiction

def topoLeafBranchCheck {n : ℕ} (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (C : TwoTopoLeafCert) (cuts : Array WordCut) (groups : List GroupLink)
    (reps : List (Fin n×Fin n)) (cls : Fin n → Fin n) (cover : ℕ) : Bool :=
  decide (0<b) &&
  cuts.toList.all (fastBlockWordCutCheck n P k b) &&
  groups.all (topoLeafLinkCheck L BL n P k b cuts) &&
  topoUnionCoverageCheck (n:=n) P k C (groups.map (cachedLinkMask BL)) reps cls cover

theorem topoLeafBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {C : TwoTopoLeafCert} {cuts : Array WordCut} {groups : List GroupLink}
    {reps : List (Fin n×Fin n)} {cls : Fin n → Fin n} {cover : ℕ}
    (h16:n≤16) (hp:WordLookupSound L) (hb:CacheLookupSound BL)
    (h:topoLeafBranchCheck L BL P k b C cuts groups reps cls cover=true) :
    Hard (wordMatrix n P) k b := by
  simp only [topoLeafBranchCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hpos,hcuts⟩,hg⟩,hu⟩:=h
  have hc:∀ C∈cuts,fastBlockWordCutCheck n P k b C=true:=by simpa using hcuts
  have he:b-1+1=b:=by omega
  have hf : ∀ w∈groups.map (cachedLinkMask BL), ∀ i j:Fin n,i≠j  → 
      w.testBit (16*i.val+j.val)=true  → 
      ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k (b-1+1) := by
    intro w hw i j hne hbit
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hw
    rw [he]
    exact topoLeafLinkCheck_sound hp hb hc (hg r hr) i j hne hbit
  simpa only [he] using topoUnionCoverageCheck_sound h16 hf hu

inductive TopoLeafRule where
  | other (r : Rule)
  | grouped (C : TwoTopoLeafCert) (cuts : Array WordCut) (groups : List GroupLink)
      (reps : List (ℕ×ℕ)) (classes : Array ℕ) (cover : ℕ)
def topoLeafLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : TopoLeafRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped C cuts groups reps cls cover =>
      topoLeafBranchCheck L BL c.word c.k c.b C cuts groups
        (reps.map (fun (i,j)=>(pickFin hn i,pickFin hn j)))
        (fun i=>pickFin hn cls[i.val]!) cover
  else false

theorem topoLeafLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : TopoLeafRule)
    (hp:WordLookupSound L) (hb:CacheLookupSound BL) (h:topoLeafLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [topoLeafLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r =>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped C cuts groups reps cls cover =>
      exact topoLeafBranchCheck_sound h16 hp hb h
  · simp [topoLeafLookupStep,hn] at h

def checkedTopoLeafStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedCacheBatch) (c : WordClaim) (r : TopoLeafRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : topoLeafLookupStep (dataLookup data) (localCacheLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,topoLeafLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localCacheLookup_sound batches) h⟩

#print axioms checkedTopoLeafStepPure
end SelectionProjection.Certificate.WideGeneral
